use super::super::pattern::{Alternative, ArgvPattern, Atom, Element, OperandSource, OptionChoice};
use super::super::CwdPolicy;
use super::super::PatternInputGenerator;
use super::super::{support, system_state};
use crate::fuzz::GeneratedCase;

static ARGV_PATTERN: ArgvPattern = ArgvPattern::new(&[Alternative::new(&[
    Element::repeated(
        0,
        3,
        Atom::Option(OptionChoice::available(&[
            "-r",
            "-s",
            "--sysv",
            "--help",
            "--version",
        ])),
    ),
    Element::repeated(
        0,
        3,
        Atom::Operand(OperandSource::Stream {
            existing_weight: 3,
            missing_weight: 1,
            stdin_weight: 1,
            allow_repeated_stdin: true,
        }),
    ),
])]);

pub(crate) static GENERATOR: PatternInputGenerator =
    PatternInputGenerator::patterned(&ARGV_PATTERN, scenario_case)
        .with_cwd_policy(CwdPolicy::RootOnGeneration);

pub(super) fn scenario_case(iteration: usize) -> Option<GeneratedCase> {
    let fixture = system_state::basic_fixture();
    Some(match iteration {
        // BSD checksum of stdin; no operand, so no name is printed.
        0 => support::case(vec![], fixture, b"stdin bytes\n"),
        // System V checksums of several files, each followed by its name.
        1 => support::case(vec!["-s", "a.txt", "b.txt"], fixture, b""),
        // The later of -s and -r wins inside a bundle.
        2 => support::case(vec!["-sr", "-", "a.txt"], fixture, b"\0\x01\xff"),
        // A missing operand is reported and the run continues with exit 1.
        3 => support::case(vec!["a.txt", "missing.txt", "b.txt"], fixture, b""),
        // The second "-" reads what the first one left: nothing.
        4 => support::case(vec!["-", "-"], fixture, b"only once\n"),
        // A directory operand fails to read.
        5 => support::case(vec!["--sysv", "dir", "a.txt"], fixture, b""),
        // Multi-line file content.
        6 => support::case(
            vec!["-r", "a.txt", "b.txt"],
            system_state::line_fixture(),
            b"",
        ),
        // --help is handled before getopt reaches the invalid option.
        7 => support::case(vec!["--help", "-x"], fixture, b""),
        // An invalid option inside a bundle.
        8 => support::case(vec!["-rx", "a.txt"], fixture, b""),
        _ => return None,
    })
}
