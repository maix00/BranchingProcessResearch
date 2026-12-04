# Lean/Mathlib 4.36.0 downstream validation

This isolated branch starts at Research `4af56a7993222aa7ab09fa77063912770b98a584`.
It pins verified public Core `5e2c3de49bcf400ff6cd6a59de32814a6c348b09` and Lean `v4.36.0`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and upstream BrownianMotion
`8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`. See Core's
[version audit](https://github.com/maix00/BranchingProcess/blob/5e2c3de49bcf400ff6cd6a59de32814a6c348b09/docs/development/UPSTREAM_4_36_AUDIT.md)
for exact upstream source comparisons, native replacement review, full Core
checks and representative paired performance measurements.

Only dependency pins and this audit change in Research. Mathematical proof
sources, assumptions and interfaces are unchanged. The stale external
kolmogorov_extension4 package is absent; Mathlib already supplies its theorem.
Both manifests agree on all twelve Core dependency SHAs. No floating version
is used. The new Core checkout is the exact public commit; build artifacts
are reused from that identical checked source/dependency tree, with no
LEAN_PATH override or path dependency in the committed configuration.

All checks exit zero, including the full Research build, 51 fresh independent
literature modules / 118 named axiom audits,
the original-model result interfaces and four tooling tests.

| Step | Wall seconds | Child CPU seconds |
| --- | ---: | ---: |
| build | 96.82 | 389.35 |
| literature | 317.03 | 421.84 |
| native | 14.95 | 20.23 |
| tooling | 0.14 | 0.11 |

Full logs and version metadata are in `.lake/upstream-4-36-final/`. No proof
repair, new axiom, sorry or changed mathematical assumption was needed. This
is an isolated upgrade candidate, not a main merge or completion of Mallein
Lemma 4.8. The actual N-selected all-time event, stable-clock assembly and
restart lower speed remain the next mathematical obligations. Frozen thesis,
PDFs and the accepted mathematical branch are untouched.

A subsequent idle, explicitly warmed alternating performance recheck is
recorded in Core audit commit `07184e00653427873265eca377dfee3ceaeb034d`
([exact report](https://github.com/maix00/BranchingProcess/blob/07184e00653427873265eca377dfee3ceaeb034d/docs/development/UPSTREAM_4_36_AUDIT.md)).
This is a documentation-only Core follow-up; the verified library dependency
remains pinned to `5e2c3de49bcf400ff6cd6a59de32814a6c348b09`.
No mathematical source or dependency changed after the complete checks.

The explicitly warmed recheck found 12.0%, 25.1% and 12.8% wall-median
increases (child CPU: 11.9%, 23.8%, 12.9%). Compatibility success is therefore
not performance approval: keep both repositories on isolated candidate branches
until this cost is investigated and reviewed. No main merge is authorized by
these reports; the accepted rc2 mathematical checkpoint remains unchanged.
