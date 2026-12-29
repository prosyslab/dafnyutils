use super::super::pattern::{Alternative, ArgvPattern, Atom, Element, ValueContext, ValueSource};
use super::super::{support, PatternInputGenerator};
use crate::fuzz::{FixtureBlueprint, GeneratedCase};
use rand::{rngs::StdRng, Rng};

pub(crate) static GENERATOR: PatternInputGenerator =
    PatternInputGenerator::patterned(&ARGV_PATTERN, scenario_case)
        .with_system_state(|_, _| empty_state())
        .with_candidate_guard(in_scope)
        .with_mutation_guard(in_scope);

const MODE: Atom = Atom::Value(ValueSource::Values(&["-p", "-pP", "-Pp", "--portability"]));
const OPTION: Atom = Atom::Value(ValueSource::Values(&[
    "-p",
    "-P",
    "--portability",
    "--help",
    "--version",
    "--po",
    "--he",
    "--ver",
]));
const NAME: Atom = Atom::Value(ValueSource::Generated(name));
const SHORT_NAME: Atom = Atom::Value(ValueSource::Generated(short_name));
const INVALID: Atom = Atom::Value(ValueSource::Values(&[
    "-x",
    "-pPx",
    "-pé",
    "--bad",
    "--po=x",
    "--help=x",
    "--version=x",
    "--=x",
]));

static ARGV_PATTERN: ArgvPattern = ArgvPattern::new(&[
    Alternative::new(&[
        Element::once(MODE),
        Element::repeated(0, 2, OPTION),
        Element::repeated(0, 4, NAME),
    ]),
    Alternative::new(&[
        Element::once(MODE),
        Element::once(Atom::Literal("--")),
        Element::repeated(1, 4, NAME),
    ]),
    Alternative::new(&[Element::repeated(0, 4, SHORT_NAME)]),
    Alternative::new(&[
        Element::once(Atom::Literal("-P")),
        Element::repeated(0, 4, SHORT_NAME),
    ]),
    Alternative::new(&[Element::once(INVALID)]),
    Alternative::new(&[
        Element::once(Atom::Literal("--help")),
        Element::once(INVALID),
    ]),
]);

// Without -p the benchmark needs the file system limits for a missing name of 256 bytes or more or
// with a component longer than 14 bytes, so those names are generated only for -p and --portability.
fn in_scope(argv: &[String]) -> bool {
    let mut basic = false;
    let mut operands: &[String] = &[];
    for (index, token) in argv.iter().enumerate() {
        if token == "--" {
            operands = &argv[index + 1..];
            break;
        }
        if token == "-" || !token.starts_with('-') {
            operands = &argv[index..];
            break;
        }
        if let Some(name) = token.strip_prefix("--") {
            if !"portability".starts_with(name) {
                return true;
            }
            basic = true;
        } else if token[1..].bytes().any(|b| !matches!(b, b'p' | b'P')) {
            return true;
        } else {
            basic |= token.contains('p');
        }
    }
    basic || operands.iter().all(|name| within_portable_limits(name))
}

fn within_portable_limits(name: &str) -> bool {
    name.len() < 256 && name.split('/').all(|component| component.len() <= 14)
}

fn name_characters(rng: &mut StdRng) -> Vec<char> {
    let mut chars: Vec<_> = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-"
        .chars()
        .collect();
    if rng.random_bool(0.5) {
        chars.extend(" @'\"\\\n\té한😀".chars());
    }
    chars
}

// Components of at most 14 bytes, which the check without -p accepts for a missing name.
fn short_name(_context: &ValueContext<'_>, rng: &mut StdRng) -> String {
    let chars = name_characters(rng);
    let components: Vec<String> = (0..rng.random_range(1..=4))
        .map(|_| {
            let limit = rng.random_range(0..=14);
            let mut component = String::new();
            loop {
                let next = chars[rng.random_range(0..chars.len())];
                if component.len() + next.len_utf8() > limit {
                    return component;
                }
                component.push(next);
            }
        })
        .collect();
    components.join("/")
}

fn name(_context: &ValueContext<'_>, rng: &mut StdRng) -> String {
    let mut chars = name_characters(rng);
    chars.push('/');
    let length = if rng.random_bool(0.5) {
        rng.random_range(0..=32)
    } else {
        rng.random_range(33..=512)
    };
    (0..length)
        .map(|_| chars[rng.random_range(0..chars.len())])
        .collect()
}

fn empty_state() -> FixtureBlueprint {
    FixtureBlueprint {
        directories: Vec::new(),
        files: Vec::new(),
        symlinks: Vec::new(),
        hardlinks: Vec::new(),
    }
}

pub(super) fn scenario_case(iteration: usize) -> Option<GeneratedCase> {
    let fixture = empty_state();
    Some(match iteration {
        0 => support::case(vec!["-p", "foo/bar.txt"], fixture, b""),
        1 => support::case(vec!["-p", ""], fixture, b""),
        2 => support::case(vec!["--portability", "foo/-bar"], fixture, b""),
        3 => support::case(vec!["-p", "a@b"], fixture, b""),
        4 => support::case(vec!["-p", &"a".repeat(14)], fixture, b""),
        5 => support::case(vec!["-p", &"a".repeat(15)], fixture, b""),
        6 => support::case(vec!["-p", &("a/".repeat(127) + "a")], fixture, b""),
        7 => support::case(vec!["-p", &"a/".repeat(128)], fixture, b""),
        8 => support::case(vec!["-p", &("a".repeat(15) + "/bad@")], fixture, b""),
        9 => support::case(vec!["--portability", "foo/-bad@"], fixture, b""),
        10 => support::case(vec!["-p", "good", "bad@", ""], fixture, b""),
        11 => support::case(vec!["-p", "///"], fixture, b""),
        12 => support::case(vec!["-p", "foo", "--help"], fixture, b""),
        13 => support::case(vec!["--portability", "foo", "-p"], fixture, b""),
        14 => support::case(vec!["-pP", "foo/-bar"], fixture, b""),
        15 => support::case(vec!["-Pp", "foo/-bar"], fixture, b""),
        16 => support::case(vec!["--help", "--bad"], fixture, b""),
        17 => support::case(vec!["--bad", "--help"], fixture, b""),
        18 => support::case(vec!["--version", "--help"], fixture, b""),
        19 => support::case(vec!["--help", "--version"], fixture, b""),
        20 => support::case(vec!["-pPx"], fixture, b""),
        21 => support::case(vec!["--po=x"], fixture, b""),
        22 => support::case(vec!["--=x"], fixture, b""),
        23 => support::case(vec![], fixture, b""),
        24 => support::case(vec!["-p"], fixture, b""),
        25 => support::case(vec!["-p", "é"], fixture, b""),
        26 => support::case(vec!["-p", "a\nb"], fixture, b""),
        27 => support::case(vec!["-p", "a'b"], fixture, b""),
        28 => support::case(vec!["--portability", "--", "-"], fixture, b""),
        29 => support::case(vec!["foo/bar.txt", ""], fixture, b""),
        30 => support::case(vec!["-P", "a/-b", "a@b"], fixture, b""),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::in_scope;

    fn args(values: &[&str]) -> Vec<String> {
        values.iter().map(|value| (*value).to_string()).collect()
    }

    // Portability mode takes long names; an option after the first name is one more name.
    #[test]
    fn scope_guard_observes_the_first_operand() {
        assert!(in_scope(&args(&["-p", "abcdefghijklmno", "--help"])));
        assert!(in_scope(&args(&["--portability", "abcdefghijklmno", "-p"])));
        assert!(!in_scope(&args(&["abcdefghijklmno", "-p"])));
        assert!(!in_scope(&args(&["--", "abcdefghijklmno"])));
    }

    // Without -p only names within the portable limits are in scope.
    #[test]
    fn scope_guard_limits_names_of_the_default_check() {
        assert!(in_scope(&args(&["abcdefghijklmn/abcdefghijklmn"])));
        assert!(in_scope(&args(&["-P", "foo", "-p"])));
        assert!(!in_scope(&args(&["-P", "abcdefghijklmno"])));
        assert!(!in_scope(&args(&[&"a/".repeat(128)])));
    }
}
