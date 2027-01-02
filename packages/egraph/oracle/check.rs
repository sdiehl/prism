// Build against a local checkout of tiny-egraph. The port has no Rust dependency.
use std::process::Command;
use tiny_egraph::{
    ematch::search_pattern, rewrite, AstDepth, AstSize, EGraph, Extractor, Runner, StopReason,
};

fn main() {
    let program = std::env::args_os()
        .nth(1)
        .expect("pass the Prism comparison binary");
    let rules = [
        rewrite!("add"; "(+ ?x 0)" => "?x"),
        rewrite!("mul"; "(* ?x 1)" => "?x"),
        rewrite!("zero"; "(* ?x 0)" => "0"),
        rewrite!("swap"; "(+ ?x ?y)" => "(+ ?y ?x)"),
        rewrite!("flip"; "(* ?x ?y)" => "(* ?y ?x)"),
    ];
    let repeated = "(+ ?x ?x)".parse().unwrap();
    // Enumerate all depth-two full binary trees over four leaves and two operators.
    let mut inputs = Vec::new();
    for i in 0..2048 {
        let mut code = i;
        let mut take = |alphabet: &[char]| {
            let symbol = alphabet[code % alphabet.len()];
            code /= alphabet.len();
            symbol
        };
        let [x, y, z, w] = std::array::from_fn(|_| take(&['0', '1', 'x', 'y']));
        let [a, b, c] = std::array::from_fn(|_| take(&['+', '*']));
        inputs.push(format!("({a} ({b} {x} {y}) ({c} {z} {w}))"));
    }
    for batch in inputs.chunks(128) {
        let result = Command::new(&program).args(batch).output().unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let stdout = String::from_utf8(result.stdout).unwrap();
        assert_eq!(stdout.lines().count(), batch.len());
        for (text, line) in batch.iter().zip(stdout.lines()) {
            let mut graph = EGraph::new();
            let root = graph.add_expr(&text.parse().unwrap());
            let run = Runner::new().with_egraph(graph).run(&rules);
            assert_eq!(run.stop_reason, Some(StopReason::Saturated));
            let g = &run.egraph;
            let expected = format!(
                "{} {} {} {}",
                Extractor::new(g, AstSize).find_best(root).0,
                Extractor::new(g, AstDepth).find_best(root).0,
                g.number_of_classes(),
                search_pattern(g, &repeated).len()
            );
            assert_eq!(line, expected, "{text}");
        }
    }
    println!("{} expressions matched", inputs.len());
}
