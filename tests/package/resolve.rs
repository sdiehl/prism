//! Offline package resolution: the judgment over a build's packages.
//!
//! The driver decides whether the packages it found can be built, and the
//! standard library carries the same decision as `Project.Resolve`, which the
//! compiler written in Prism resolves its own packages with. Both are held to
//! one answer here: the same world is accepted in the same order or refused in
//! the same words.

use prism::pkg::pins::{judge, Need, Package, Refusal, World};
use prism::{interpret, with_prelude};

fn need(name: &str, pin: &str) -> Need {
    Need {
        name: name.to_string(),
        pin: pin.to_string(),
    }
}

fn package(name: &str, id: &str, runtime: &str, needs: &[(&str, &str)]) -> Package {
    Package {
        name: name.to_string(),
        id: id.to_string(),
        runtime: runtime.to_string(),
        needs: needs.iter().map(|(name, pin)| need(name, pin)).collect(),
    }
}

fn world(packages: Vec<Package>) -> World {
    World {
        runtime: "s1".to_string(),
        packages,
    }
}

// One world for each verdict, and the corners between them.
fn written() -> Vec<World> {
    vec![
        world(vec![]),
        world(vec![package("app", "", "s1", &[])]),
        // A chain, a diamond and a fork, each given out of order.
        world(vec![
            package("text", "bb", "s1", &[]),
            package("app", "", "s1", &[("json", "aa")]),
            package("json", "aa", "s1", &[("text", "bb")]),
        ]),
        world(vec![
            package("d", "dd", "s1", &[]),
            package("c", "cc", "s1", &[("d", "dd")]),
            package("b", "", "s1", &[("d", "dd")]),
            package("a", "", "s1", &[("c", "cc"), ("b", "")]),
        ]),
        world(vec![
            package("z", "", "s1", &[("m", ""), ("b", "")]),
            package("m", "", "s1", &[("a", "")]),
            package("b", "", "s1", &[]),
            package("a", "", "s1", &[]),
        ]),
        // Cycles: a package that needs itself, a pair, and two at once.
        world(vec![package("a", "", "s1", &[("a", "")])]),
        world(vec![
            package("a", "", "s1", &[("b", "bb")]),
            package("b", "bb", "s1", &[("a", "")]),
        ]),
        world(vec![
            package("q", "", "s1", &[("r", "")]),
            package("r", "", "s1", &[("q", "")]),
            package("c", "", "s1", &[("d", ""), ("q", "")]),
            package("d", "", "s1", &[("e", "")]),
            package("e", "", "s1", &[("c", "")]),
        ]),
        // A cycle is reported before the pin it also leaves unmet.
        world(vec![
            package("a", "", "s1", &[("b", ""), ("gone", "ff")]),
            package("b", "", "s1", &[("a", "")]),
        ]),
        // One package at two pins, and at a pin and a path.
        world(vec![
            package("a", "", "s1", &[("lib", "aa"), ("b", "")]),
            package("b", "", "s1", &[("lib", "bb")]),
            package("lib", "aa", "s1", &[]),
            package("lib", "bb", "s1", &[]),
        ]),
        world(vec![
            package("a", "", "s1", &[("lib", ""), ("b", "")]),
            package("b", "", "s1", &[("lib", "bb")]),
            package("lib", "", "s1", &[]),
            package("lib", "bb", "s1", &[]),
        ]),
        // A pin and a path with nothing behind them.
        world(vec![package("a", "", "s1", &[("lib", "aa")])]),
        world(vec![package("a", "", "s1", &[("lib", "")])]),
        world(vec![
            package("a", "", "s1", &[("lib", "aa")]),
            package("lib", "", "s1", &[]),
        ]),
        // A pin that leads to another package, and one bundle under two names.
        world(vec![
            package("a", "", "s1", &[("lib", "aa")]),
            package("other", "aa", "s1", &[]),
        ]),
        world(vec![
            package("a", "", "s1", &[("lib", "aa"), ("alias", "aa")]),
            package("lib", "aa", "s1", &[]),
            package("alias", "aa", "s1", &[]),
        ]),
        // A bundle from another standard library. A local package is never stale.
        world(vec![
            package("a", "", "s0", &[("lib", "aa")]),
            package("lib", "aa", "s0", &[]),
        ]),
        world(vec![package("a", "", "s0", &[])]),
        // A missing pin is reported before a stale bundle.
        world(vec![
            package("a", "", "s1", &[("lib", "aa"), ("zed", "zz")]),
            package("lib", "aa", "s0", &[]),
        ]),
    ]
}

const NAMES: [&str; 5] = ["a", "b", "c", "d", "e"];
const PINS: [&str; 3] = ["", "p1", "p2"];
const RUNTIMES: [&str; 3] = ["s1", "s1", "s0"];

// Draws below a bound, the same ones on every run.
struct Draws(u64);

impl Draws {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(self.0 >> 33).unwrap() % bound
    }
}

// Small worlds over few names and few pins, so that cycles, conflicts, missing
// pins and wrong names all turn up often.
fn loose(draws: &mut Draws) -> World {
    let packages = (0..=draws.below(5))
        .map(|_| {
            let needs = (0..draws.below(3))
                .map(|_| need(NAMES[draws.below(5)], PINS[draws.below(3)]))
                .collect();
            Package {
                name: NAMES[draws.below(5)].to_string(),
                id: PINS[draws.below(3)].to_string(),
                runtime: RUNTIMES[draws.below(3)].to_string(),
                needs,
            }
        })
        .collect();
    world(packages)
}

// Worlds that build: each package has its own name and needs only later ones,
// at the pins they hold. They are given in a drawn order.
fn sound(draws: &mut Draws) -> World {
    let count = 3 + draws.below(3);
    let ids: Vec<String> = (0..count)
        .map(|at| match draws.below(2) {
            0 => String::new(),
            _ => format!("p{at}"),
        })
        .collect();
    let mut packages: Vec<Package> = (0..count)
        .map(|at| Package {
            name: NAMES[at].to_string(),
            id: ids[at].clone(),
            runtime: "s1".to_string(),
            needs: (at + 1..count)
                .filter(|_| draws.below(2) == 0)
                .map(|to| need(NAMES[to], &ids[to]))
                .collect(),
        })
        .collect();
    packages.rotate_left(draws.below(count));
    world(packages)
}

fn drawn() -> Vec<World> {
    let mut draws = Draws(0x2545_f491_4f6c_dd1d);
    let loose: Vec<World> = (0..200).map(|_| loose(&mut draws)).collect();
    let sound = (0..60).map(|_| sound(&mut draws));
    loose.into_iter().chain(sound).collect()
}

fn text(value: &str) -> String {
    format!("\"{value}\"")
}

// A world as the Prism expression that builds it.
fn expression(world: &World) -> String {
    let packages: Vec<String> = world
        .packages
        .iter()
        .map(|package| {
            let needs: Vec<String> = package
                .needs
                .iter()
                .map(|need| format!("Need({}, {})", text(&need.name), text(&need.pin)))
                .collect();
            format!(
                "Package({}, {}, {}, [{}])",
                text(&package.name),
                text(&package.id),
                text(&package.runtime),
                needs.join(", ")
            )
        })
        .collect();
    format!("World({}, [{}])", text(&world.runtime), packages.join(", "))
}

fn verdict(world: &World) -> String {
    match judge(world) {
        Ok(order) => format!("ok {}", order.join(",")),
        Err(refusal) => format!("no {refusal}"),
    }
}

#[test]
fn the_library_judges_a_world_as_the_driver_does() {
    let worlds: Vec<World> = written().into_iter().chain(drawn()).collect();
    let expressions: Vec<String> = worlds.iter().map(expression).collect();
    let program = format!(
        include_str!("../fixtures/manifest/resolve.pr.in"),
        worlds = expressions.join(",\n      "),
    );
    let run = interpret(&with_prelude(&program)).unwrap_or_else(|e| panic!("{e}\n{program}"));
    let library: Vec<&str> = run.term.lines().collect();
    assert_eq!(library.len(), worlds.len());
    for ((world, expression), library) in worlds.iter().zip(&expressions).zip(library) {
        assert_eq!(library, verdict(world), "{expression}");
    }

    // The drawn worlds reach every verdict, so the agreement above is not an
    // agreement over acceptances alone.
    let reached = |want: fn(&Result<Vec<String>, Refusal>) -> bool| {
        worlds.iter().filter(|world| want(&judge(world))).count()
    };
    assert!(reached(|verdict| matches!(verdict, Ok(order) if order.len() > 2)) > 5);
    assert!(reached(|verdict| matches!(verdict, Err(Refusal::Cycle(_)))) > 5);
    assert!(reached(|verdict| matches!(verdict, Err(Refusal::Conflict { .. }))) > 5);
    assert!(reached(|verdict| matches!(verdict, Err(Refusal::Missing { .. }))) > 5);
    assert!(reached(|verdict| matches!(verdict, Err(Refusal::Misnamed { .. }))) > 5);
    assert!(reached(|verdict| matches!(verdict, Err(Refusal::Stale { .. }))) > 1);
}

#[test]
fn an_accepted_world_puts_every_package_after_its_needs() {
    for world in written().into_iter().chain(drawn()) {
        let Ok(order) = judge(&world) else { continue };
        let place = |name: &str| order.iter().position(|at| at == name).unwrap();
        for package in &world.packages {
            for need in &package.needs {
                assert!(place(&need.name) < place(&package.name), "{order:?}");
            }
        }
    }
}
