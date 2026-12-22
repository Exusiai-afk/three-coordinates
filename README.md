# Three coordinates suffice

[English research note](ThreeCoordinates.md) · [中文证明](ThreeCoordinates.zh-CN.md) · [Main results](Results.lean) · [Interval theorem](Boxes.lean) · [Axiom audit](Audit.lean)

For Tomar's k-ary good box with common side k+1, the minimum dimension is 4 for k = 3, 4, 5 and 3 for k = 6 through 11. The smallest ternary example yields 217 disjoint side-seven cubes on the three-torus of side 43. Theorems, limitations, and links to the problem are in the notes. AI-generated research material, 22 December 2026. No publication or independent review is claimed.

## Reproduce

Use the extracted directory containing this README. Python 3.10+ suffices for the first two commands. No SAT solver, network access or third-party Python packages are needed for either check.

~~~sh
python verify.py --positive-only
python verify.py
~~~

The second command also regenerates the three CNFs and checks every retained inference in the three compressed refutations. Final empty clause IDs are 2772, 9493 and 54613. A line containing a deletion is ignored. Every retained inference is checked by reverse unit propagation.

For the Lean development use Lean 4.24.0 and the pinned mathlib revision in the Lake manifest. With elan, Lake, Git and Python installed, obtain dependencies if needed and run the complete replay.

~~~sh
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Card Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic.Ring Mathlib.Tactic.Linarith
lake env python replay.py
~~~

Alternatively, with the appropriate lean executable already on PATH and the prebuilt mathlib and dependency olean directories on LEAN_PATH, run `python replay.py` directly. That route was tested on Windows with Python 3.12. The script runs both certificate checks, expands the compressed proofs, prepares the clause descriptions, compiles all Lean modules in dependency order and runs the audit with warnings as errors. It writes local build products only. The package does not include Lean binaries or mathlib.

## What to inspect

| File | Purpose |
|---|---|
| Threshold.lean | Code definition, one- and two-coordinate upper bounds, transfer in the ratio and the sharp upper endpoint |
| Checker.lean | Three-dimensional skeleton definition and soundness of the direct checks of both rows and images |
| Boxes.lean | Six finite witnesses and the theorem for every rational ratio in the six intervals |
| Dimension.lean | Good boxes in arbitrary dimension, transfer in the tested range and four-dimensional witnesses |
| Local.lean | Bijection onto residue classes and local verification of every Boolean input clause |
| ProofCheck.lean, No3.lean, No4.lean, No5.lean | Verified LRAT refutations and exclusion of three-dimensional skeletons at 3, 4, 5 |
| Results.lean | Minimal arity and minimum dimension |
| Audit.lean | Theorem statements and a failing check for unexpected axioms |
| verify.py, prepare.py | Independent checks and generation of untrusted inputs for Lean |

The finite checks use Lean's `native_decide`, which adds `Lean.ofReduceBool` and `Lean.trustCompiler` to the permitted dependencies. The general upper bounds, transfer between rational ratios, and correctness of the checkers are audited with the standard `propext`, `Classical.choice` and `Quot.sound` only. No external solver result is accepted as an axiom. Source priority and the interpretation of formal definitions require human review.

## Data and optional search

Each key of `boxes.json` is k. Each group of three consecutive numbers is a row of the skeleton in the box coordinates. Multiply by minus (k+1) modulo k(k+1)+1 and append the origin to obtain the circle code. The optional command `node emit.mjs` regenerates Boxes.lean. It is already present. The compressed LRAT data are inputs to both verifiers. No search is needed to reproduce any theorem.

To rediscover a model with CaDiCaL 2.1.2 on PATH, run `python search.py 6`. For k = 9 and 11 the discovery runs used `--corners` to fix selected boundary choices. Those choices play no role in the proofs. A failure under such restrictions says nothing about unrestricted existence. The negative proofs used unrestricted instances.

## 中文复核说明

在解压目录运行 `python verify.py` 即可独立检查六组三维构造、三组四维构造和三份无解证明。已备好 Lean 和 mathlib 的环境可继续运行 `python replay.py`。输出中的 `interval` 是所有编码的首个突破维数定理，`min_dimension` 是好盒范围内的维数分类。这两个结论的适用范围不同。
