//! The embedded standard library.
//!
//! Curated modules shipped inside the compiler binary and resolved like any
//! other import, from the lowest-priority root in the module search path. The
//! small always-on prelude (`lib/prelude.pr`) opens these with glob imports so
//! their names are in unqualified scope everywhere; a project module reaches
//! them explicitly with `import Data.List` and friends.
//!
//! Each entry maps a dotted module path to its source text. A project that
//! defines a module of the same name shadows the stdlib one, since project roots
//! are searched first.

/// Dotted module path to source, in dependency order (leaves first) for
/// readability; resolution order does not depend on it.
pub const STDLIB: &[(&str, &str)] = &[
    ("Data.List", include_str!("../lib/std/Data/List.pr")),
    ("Data.Maybe", include_str!("../lib/std/Data/Maybe.pr")),
    ("Data.Result", include_str!("../lib/std/Data/Result.pr")),
    ("Data.Map", include_str!("../lib/std/Data/Map.pr")),
    ("Data.Set", include_str!("../lib/std/Data/Set.pr")),
    ("Data.Index", include_str!("../lib/std/Data/Index.pr")),
    ("Data.IntMap", include_str!("../lib/std/Data/IntMap.pr")),
    ("Data.IntSet", include_str!("../lib/std/Data/IntSet.pr")),
    ("Data.BitSet", include_str!("../lib/std/Data/BitSet.pr")),
    ("Data.Deque", include_str!("../lib/std/Data/Deque.pr")),
    ("Data.Worklist", include_str!("../lib/std/Data/Worklist.pr")),
    (
        "Data.PagedArray",
        include_str!("../lib/std/Data/PagedArray.pr"),
    ),
    (
        "Data.PriorityQueue",
        include_str!("../lib/std/Data/PriorityQueue.pr"),
    ),
    ("Data.SmallMap", include_str!("../lib/std/Data/SmallMap.pr")),
    ("Data.Ordered", include_str!("../lib/std/Data/Ordered.pr")),
    ("Data.Char", include_str!("../lib/std/Data/Char.pr")),
    ("Data.String", include_str!("../lib/std/Data/String.pr")),
    (
        "Data.String.Builder",
        include_str!("../lib/std/Data/String/Builder.pr"),
    ),
    ("Data.Pretty", include_str!("../lib/std/Data/Pretty.pr")),
    ("Data.Foldable", include_str!("../lib/std/Data/Foldable.pr")),
    ("Data.Monad", include_str!("../lib/std/Data/Monad.pr")),
    ("Data.Monoid", include_str!("../lib/std/Data/Monoid.pr")),
    (
        "Data.Contravariant",
        include_str!("../lib/std/Data/Contravariant.pr"),
    ),
    (
        "Data.Bifunctor",
        include_str!("../lib/std/Data/Bifunctor.pr"),
    ),
    ("Data.Checked", include_str!("../lib/std/Data/Checked.pr")),
    ("Data.Grid", include_str!("../lib/std/Data/Grid.pr")),
    ("Data.Vec", include_str!("../lib/std/Data/Vec.pr")),
    ("Data.Matrix", include_str!("../lib/std/Data/Matrix.pr")),
    ("Data.Tensor", include_str!("../lib/std/Data/Tensor.pr")),
    (
        "Data.StaticTensor",
        include_str!("../lib/std/Data/StaticTensor.pr"),
    ),
    (
        "Data.FlatArray",
        include_str!("../lib/std/Data/FlatArray.pr"),
    ),
    ("Data.Frozen", include_str!("../lib/std/Data/Frozen.pr")),
    ("Teleport", include_str!("../lib/std/Teleport.pr")),
    ("Replay", include_str!("../lib/std/Replay.pr")),
    ("Concurrent", include_str!("../lib/std/Concurrent.pr")),
    ("Quickcheck", include_str!("../lib/std/Quickcheck.pr")),
    ("Wire", include_str!("../lib/std/Wire.pr")),
    ("Config", include_str!("../lib/std/Config.pr")),
    ("Data.Bytes", include_str!("../lib/std/Data/Bytes.pr")),
    (
        "Data.Bytes.Builder",
        include_str!("../lib/std/Data/Bytes/Builder.pr"),
    ),
    ("Net", include_str!("../lib/std/Net.pr")),
    ("Path", include_str!("../lib/std/Path.pr")),
    ("Proc", include_str!("../lib/std/Proc.pr")),
    ("Shell", include_str!("../lib/std/Shell.pr")),
    ("Glob", include_str!("../lib/std/Glob.pr")),
    ("Filesystem", include_str!("../lib/std/Filesystem.pr")),
    ("Temp", include_str!("../lib/std/Temp.pr")),
    ("Toml", include_str!("../lib/std/Toml.pr")),
    ("Project", include_str!("../lib/std/Project.pr")),
    (
        "Project.Resolve",
        include_str!("../lib/std/Project/Resolve.pr"),
    ),
    ("Project.Edit", include_str!("../lib/std/Project/Edit.pr")),
    ("Project.Toml", include_str!("../lib/std/Project/Toml.pr")),
    (
        "Project.Vendor",
        include_str!("../lib/std/Project/Vendor.pr"),
    ),
    ("Incr", include_str!("../lib/std/Incr.pr")),
    ("Test", include_str!("../lib/std/Test.pr")),
    ("Test.Bench", include_str!("../lib/std/Test/Bench.pr")),
    ("Test.Corpus", include_str!("../lib/std/Test/Corpus.pr")),
    (
        "Test.Differential",
        include_str!("../lib/std/Test/Differential.pr"),
    ),
    (
        "Test.Generator",
        include_str!("../lib/std/Test/Generator.pr"),
    ),
    ("Test.Leak", include_str!("../lib/std/Test/Leak.pr")),
    (
        "Test.Metamorphic",
        include_str!("../lib/std/Test/Metamorphic.pr"),
    ),
    ("Test.Mutation", include_str!("../lib/std/Test/Mutation.pr")),
    (
        "Test.Observation",
        include_str!("../lib/std/Test/Observation.pr"),
    ),
    ("Test.Reduce", include_str!("../lib/std/Test/Reduce.pr")),
    (
        "Test.Regression",
        include_str!("../lib/std/Test/Regression.pr"),
    ),
    ("Test.Replay", include_str!("../lib/std/Test/Replay.pr")),
    ("Test.Snapshot", include_str!("../lib/std/Test/Snapshot.pr")),
    ("Blit", include_str!("../lib/std/Blit.pr")),
    ("Time", include_str!("../lib/std/Time.pr")),
    ("Json", include_str!("../lib/std/Json.pr")),
    ("Sequence", include_str!("../lib/std/Sequence.pr")),
    ("Cli", include_str!("../lib/std/Cli.pr")),
    ("Cli.Schema", include_str!("../lib/std/Cli/Schema.pr")),
    ("Toolchain", include_str!("../lib/std/Toolchain.pr")),
    ("Arena", include_str!("../lib/std/Arena.pr")),
    ("Math", include_str!("../lib/std/Math.pr")),
    ("Data.Graph", include_str!("../lib/std/Data/Graph.pr")),
    ("Data.Lattice", include_str!("../lib/std/Data/Lattice.pr")),
    ("Data.Fixpoint", include_str!("../lib/std/Data/Fixpoint.pr")),
    ("Control.State", include_str!("../lib/std/Control/State.pr")),
    (
        "Control.Reader",
        include_str!("../lib/std/Control/Reader.pr"),
    ),
    (
        "Control.Writer",
        include_str!("../lib/std/Control/Writer.pr"),
    ),
    ("Control.Fresh", include_str!("../lib/std/Control/Fresh.pr")),
    ("Control.Layer", include_str!("../lib/std/Control/Layer.pr")),
    (
        "Control.Recursion",
        include_str!("../lib/std/Control/Recursion.pr"),
    ),
    (
        "Control.Rewrite",
        include_str!("../lib/std/Control/Rewrite.pr"),
    ),
    (
        "Data.Traversal",
        include_str!("../lib/std/Data/Traversal.pr"),
    ),
    (
        "Control.Checkpoint",
        include_str!("../lib/std/Control/Checkpoint.pr"),
    ),
    ("Control.Query", include_str!("../lib/std/Control/Query.pr")),
    ("Control.Scope", include_str!("../lib/std/Control/Scope.pr")),
    ("Control.Unify", include_str!("../lib/std/Control/Unify.pr")),
    ("Data.Blake3", include_str!("../lib/std/Data/Blake3.pr")),
    ("Data.Sha256", include_str!("../lib/std/Data/Sha256.pr")),
    ("Data.Dataflow", include_str!("../lib/std/Data/Dataflow.pr")),
    ("Data.Doc", include_str!("../lib/std/Data/Doc.pr")),
    ("Data.HashCons", include_str!("../lib/std/Data/HashCons.pr")),
    ("Data.MultiMap", include_str!("../lib/std/Data/MultiMap.pr")),
    (
        "Data.NameSupply",
        include_str!("../lib/std/Data/NameSupply.pr"),
    ),
    (
        "Data.SourceMap",
        include_str!("../lib/std/Data/SourceMap.pr"),
    ),
    (
        "Data.Provenance",
        include_str!("../lib/std/Data/Provenance.pr"),
    ),
    ("Data.TreeDiff", include_str!("../lib/std/Data/TreeDiff.pr")),
    ("Data.SpanMap", include_str!("../lib/std/Data/SpanMap.pr")),
    (
        "Data.Substitution",
        include_str!("../lib/std/Data/Substitution.pr"),
    ),
    ("Syntax.Source", include_str!("../lib/std/Syntax/Source.pr")),
    ("Syntax.Token", include_str!("../lib/std/Syntax/Token.pr")),
    ("Syntax.Lex", include_str!("../lib/std/Syntax/Lex.pr")),
    ("Syntax.Layout", include_str!("../lib/std/Syntax/Layout.pr")),
    ("Syntax.Query", include_str!("../lib/std/Syntax/Query.pr")),
    ("Syntax.Ast", include_str!("../lib/std/Syntax/Ast.pr")),
    (
        "Syntax.TcInput",
        include_str!("../lib/std/Syntax/TcInput.pr"),
    ),
    ("Syntax.Codec", include_str!("../lib/std/Syntax/Codec.pr")),
    ("Syntax.Walk", include_str!("../lib/std/Syntax/Walk.pr")),
    (
        "Syntax.Analysis",
        include_str!("../lib/std/Syntax/Analysis.pr"),
    ),
    (
        "Syntax.Diagnostic",
        include_str!("../lib/std/Syntax/Diagnostic.pr"),
    ),
    ("Syntax.Report", include_str!("../lib/std/Syntax/Report.pr")),
    ("Syntax.Cursor", include_str!("../lib/std/Syntax/Cursor.pr")),
    (
        "Syntax.Parse.Support",
        include_str!("../lib/std/Syntax/Parse/Support.pr"),
    ),
    (
        "Syntax.Parse.Build",
        include_str!("../lib/std/Syntax/Parse/Build.pr"),
    ),
    (
        "Syntax.Parse.TypeSemantics",
        include_str!("../lib/std/Syntax/Parse/TypeSemantics.pr"),
    ),
    (
        "Syntax.Parse.GeneratedControl",
        include_str!("../lib/std/Syntax/Parse/GeneratedControl.pr"),
    ),
    (
        "Syntax.Parse.GeneratedType",
        include_str!("../lib/std/Syntax/Parse/GeneratedType.pr"),
    ),
    (
        "Syntax.Parse.PatternSemantics",
        include_str!("../lib/std/Syntax/Parse/PatternSemantics.pr"),
    ),
    (
        "Syntax.Parse.GeneratedPattern",
        include_str!("../lib/std/Syntax/Parse/GeneratedPattern.pr"),
    ),
    (
        "Syntax.Parse.Type",
        include_str!("../lib/std/Syntax/Parse/Type.pr"),
    ),
    (
        "Syntax.Parse.Pattern",
        include_str!("../lib/std/Syntax/Parse/Pattern.pr"),
    ),
    (
        "Syntax.Parse.Expr",
        include_str!("../lib/std/Syntax/Parse/Expr.pr"),
    ),
    (
        "Syntax.Parse.DeclClass",
        include_str!("../lib/std/Syntax/Parse/DeclClass.pr"),
    ),
    (
        "Syntax.Parse.DeclStable",
        include_str!("../lib/std/Syntax/Parse/DeclStable.pr"),
    ),
    (
        "Syntax.Parse.Decl",
        include_str!("../lib/std/Syntax/Parse/Decl.pr"),
    ),
    ("Syntax.Parse", include_str!("../lib/std/Syntax/Parse.pr")),
    (
        "Syntax.Resolved",
        include_str!("../lib/std/Syntax/Resolved.pr"),
    ),
    ("Syntax.Edit", include_str!("../lib/std/Syntax/Edit.pr")),
    ("Syntax.Rename", include_str!("../lib/std/Syntax/Rename.pr")),
    ("Syntax.Flow", include_str!("../lib/std/Syntax/Flow.pr")),
    (
        "Syntax.Identity",
        include_str!("../lib/std/Syntax/Identity.pr"),
    ),
    (
        "Syntax.Format.Text",
        include_str!("../lib/std/Syntax/Format/Text.pr"),
    ),
    (
        "Syntax.Format.Doc",
        include_str!("../lib/std/Syntax/Format/Doc.pr"),
    ),
    (
        "Syntax.Format.Context",
        include_str!("../lib/std/Syntax/Format/Context.pr"),
    ),
    (
        "Syntax.Format.Ops",
        include_str!("../lib/std/Syntax/Format/Ops.pr"),
    ),
    (
        "Syntax.Format.Type",
        include_str!("../lib/std/Syntax/Format/Type.pr"),
    ),
    (
        "Syntax.Format.Pat",
        include_str!("../lib/std/Syntax/Format/Pat.pr"),
    ),
    (
        "Syntax.Format.Expr",
        include_str!("../lib/std/Syntax/Format/Expr.pr"),
    ),
    (
        "Syntax.Format.Decl",
        include_str!("../lib/std/Syntax/Format/Decl.pr"),
    ),
    ("Syntax.Format", include_str!("../lib/std/Syntax/Format.pr")),
    (
        "Data.Validation",
        include_str!("../lib/std/Data/Validation.pr"),
    ),
    (
        "Control.Validate",
        include_str!("../lib/std/Control/Validate.pr"),
    ),
    (
        "Data.UnionFind",
        include_str!("../lib/std/Data/UnionFind.pr"),
    ),
    (
        "Data.UnionFind.Payload",
        include_str!("../lib/std/Data/UnionFind/Payload.pr"),
    ),
    ("Control.Solve", include_str!("../lib/std/Control/Solve.pr")),
    ("Data.Name", include_str!("../lib/std/Data/Name.pr")),
    ("Data.Scope", include_str!("../lib/std/Data/Scope.pr")),
    (
        "Data.Environment",
        include_str!("../lib/std/Data/Environment.pr"),
    ),
    ("Data.Bind", include_str!("../lib/std/Data/Bind.pr")),
    ("Data.Intern", include_str!("../lib/std/Data/Intern.pr")),
    ("Data.Diff", include_str!("../lib/std/Data/Diff.pr")),
    ("Data.Optic", include_str!("../lib/std/Data/Optic.pr")),
];
