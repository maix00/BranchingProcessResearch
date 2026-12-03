# L¹ Convergence of the Leftmost Particle Position and Speed Asymptotics

The full mathematical development remains in BranchingProcess Core. Research
contains source reproductions, independent statements, model-identification
proofs and verification entry points. Four-repository publication and cutover
preparation continue; this result will not be registered with Palomar. No
novelty, priority, collaborator consent or endorsement is asserted.

Two theorem names share one prospective Challenge/Solution/Comparator and one
metadata document:

- `BranchProc.Research.NBranchingRandomWalk.tendsto_eLpNorm_one_minimumPosition_sub_linear_drift`: the specified-time
  leftmost particle position L¹ limit for every 0≤a≤1, including the weak-moment single-root case.
- `BranchProc.Research.NBranchingRandomWalk.exists_speed_with_drift_logSq_limit`: a deterministic
  fixed-capacity speed, a.s./L¹ convergence from every deterministic nonempty
  finite initial cloud, and the precise large-N logarithmic correction.

The independent signatures are in `Solution.lean`. They assume β>0, no empty
branch a.s., EΣexp(-βX)=exp(-βv), centered tilted increment β(X−v) with positive
finite variance σ², the displayed weak reproductive tail, and integrability of
the positive minimum displacement. No original ψ(β)=0, neighboring exponential
moment, supplied ordering, high leftmost moment or law equivalence is assumed.
This is not path-uniform L¹ convergence or the complete stable-spine theorem.

## What is independently defined and proved

`Definitions.lean` imports Mathlib only. Optional natural slots preserve offspring
multiplicity and consider every child, not the first N raw slots. The intrinsic
first-N specification covers finite/infinite candidates and ties. The position
is the initial value plus accumulated branch displacements; the field law is an
IID product, with empty configurations explicitly totalized.

`ModelBridge.lean` proves the actual first-N selection, full selected population,
particle positions, leftmost positions, common-root observations, IID field law, weighted
family/child law, spinal law, leftmost displacement and tail predicate equal to
the Core model. It also proves a.e. selection admissibility at every generation
from only β>0 and finite expected negative exponential weight: the fallback is
not secretly changing the probabilistic model. These identities are conclusions,
not assumptions of either theorem. The samplewise identities compare two
definitions on the same raw field; they do not equate raw and locally sorted
descendant addresses. That law transport remains in the existing Core proof.
`Solution.lean` uses the model identities to transfer the two
verified original-law Core theorems. The former Core-only interface is removed.

## Independent comparison

```
python3 scripts/check-result-interface.py
python3 Results/NBranchingRandomWalk/materialize.py
```

The materializer maintains the ordinary committed nested project in
`Results/NBranchingRandomWalk/`, including its Mathlib-only `Challenge.lean`.
Only the two comparison targets intentionally have placeholders. The parent
Research library excludes Challenge; Definitions, ModelBridge and Solution
have no holes. The Challenge stays within 300 lines/32 KiB, checked by the
materializer. The nested project has a contained path dependency on the parent
Research checkout; the parent depends on Core at one fixed Git SHA and does not
require the nested project. There is no dependency cycle or maintained Core copy.
The Core revision is a public immutable integration commit. A credential-free
Core clone has been checked; the normal protected-main merge and independent
Research publication acceptance are recorded separately.

From `Results/NBranchingRandomWalk/`, run:

```
lake build Challenge Solution
lake env lake comparator --config comparator.json --inadvisably-no-sandbox
```

The Comparator checks both theorem types and all 23 independent model definitions,
with permitted axioms exactly propext, Classical.choice and Quot.sound, and the
NanoDa kernel enabled. Record actual logs/exit codes: local unsandboxed acceptance
is distinct from official Linux sandbox/source-policy acceptance. No official
registry submission is made by any of these commands.

`formalization.yaml` follows v0.4; `RESTART_PROVENANCE.md` distinguishes the
original thesis restart and Aïdékon's academic guidance from later AI-assisted
weak-moment work, and separates successful-position expectation, failure-event
contribution and waiting time. Source comparison and coordinated publication checks remain separate from
local kernel verification. No Palomar registration is planned. Hexagon remains paused.
