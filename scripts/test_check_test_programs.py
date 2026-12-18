import unittest
from pathlib import Path

from check_test_programs import violations


class TestPrograms(unittest.TestCase):
    def check(self, source, path="tests/compiler/example.rs"):
        return list(violations(Path(path), source))

    def test_inline_and_formatted(self):
        source = r'''
        let a = "fn f() = \"yes\"\nfn g() = f()\n";
        let b = format!("effect Ask\n  ask() : Int\n\
            fn main() = {body}");
        '''
        self.assertEqual(self.check(source), [2, 3])
        self.assertEqual(self.check(source, "src/tc/tests.rs"), [2, 3])
        self.assertEqual(self.check(source, "tests/formatter/fmt.rs"), [2, 3])
        self.assertEqual(self.check(source, "crates/prism-cli/src/cli/explain/a.rs"), [])

    def test_lexical_boundaries(self):
        source = r'''
        // "fn f() = 1\n\n"
        /* /* nested */ "fn g() = 2\n\n" */
        let quote = '"';
        let a = r##"fn f() = "fn f() = 1\n\n"
        "##;
        let b = "fn f() = \"\\n\\n\"\n";
        let output = "42\n42\n";
        let c = "fn main() =\n  println(1)\n";
        '''
        self.assertEqual(self.check(source), [9])

    def test_exception_is_literal_specific(self):
        source = r'"  fn main() =\r\n\t\tlet x = 1 in x\r\n", "fn f() = 2\n\n"'
        self.assertEqual(self.check(source, "crates/prism-syntax/src/lex/mod.rs"), [1])
        self.assertEqual(self.check(source), [1, 1])


if __name__ == "__main__":
    unittest.main()
