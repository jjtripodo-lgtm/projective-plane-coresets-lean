# Verification report

This package contains the exact 24-target challenge and proof modules checked in the December 26, 2026 local replay. All 24 target declarations and the five intermediate declarations examined used only propext, Classical.choice and Quot.sound. The 24 deliberate statement placeholders occur only in ProjectiveChallenge.lean; solution modules do not import that module. The Lean solution has no proof holes.

## Local checks

* Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib (fc4f59e577feb1a4956671bc04ac18aaaf8cd842) used. An independent fresh strict replay rebuilt 102 proof modules (warnings treated as errors) and checked the separate challenge. Transcript: strict-replay.txt.
* Lake Comparator 5.0.0-src+611c117, with the unmodified configuration and default sandbox, compared 24 targets and Lean accepted the solution. Final comparison exited 0.
* The pinned con-ron checker, in verified mode under Bubblewrap, accepted 58,990 declarations (including dependencies) and exited 0. The advisory NanoDa replay reported 61,164 declarations, including the constructors and recursors separately, with no errors and standard axioms only.
* Both export-based checks ran on the same immutable inputs in offline Linux guests with no network device or shared host directory and a read-only input volume. Earlier local mounting and resource errors were environmental, not successful checks. The final protected guest run succeeded.

These are local protected replays, not a Palomar registration or external endorsement; a registry can independently rebuild and verify the submitted version. No human peer review or priority claim is made.

| Input | SHA-256 |
|---|---|
| ProjectiveChallenge.lean | 9734acd126767a23424ae0f3762f63919dee55b31efe95a0feb314fe4f44affc |
| ProjectiveSolution.lean | 7abf06f538bda97fe524bfcb64486ffc2169e15da43c9e88b0a26f0a3f777b96 |
| comparator.json | 52da61029eec56b7de4d5593fcc558fdf591971c52da35ce92f90827686d6321 |
| ProjectiveChallenge.ndjson | 064e1e25844861e3fdd2da1d68343f592f954b367432a134ffb3282cea0cd987 |
| ProjectiveSolution.ndjson | e6a15d0cfe2348a615c44ed3e07e4173978a25ff538349e020b0e731bbd1c61b |

See README.md and verify.py for reproduction. The original protected command ran without a sandbox override. The formalization covers simultaneous emissions; smooth reception arguments, finite-plane motivation and sphere comparison in the paper are outside the formalized claim.
