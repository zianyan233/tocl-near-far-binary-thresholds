# Two layers suffice for near and far modalities with binary rational thresholds

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Kutz et al., Section 6, Question (3)](https://www.inf.unibz.it/~okutz/resources/metric_tocl.pdf#page=32). Satisfiability for MS# with binary nonnegative rational thresholds is ExpTime-complete over metric and directed triangular spaces. This includes nominals and strict and exact named comparisons. The NExpTime upper bounds without triangles already follow from their Theorem 5.1.

[Kutz 等，§6 第 (3) 问](https://www.inf.unibz.it/~okutz/resources/metric_tocl.pdf#page=32)。二进制非负有理阈值 MS# 在度量及有向三角距离空间上的可满足性为 ExpTime 完全，包含单点、具名严格比较及等式。无三角约束的两类已有原文定理 5.1 的 NExpTime 上界。

## Verification

Lean 4.37.0, Std only, sh verify.sh. 29 axiom reports. Layers.Grid.compression constructs a truth-preserving bounded integer model, retaining symmetry when present. Width and injectivity certify the record encoding. The full grid reduction, algorithm, time and size estimates, and hardness proof are on paper.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Kutz, Wolter, Sturm, Suzuki and Zakharyaschev · ACM TOCL 4(2), 260–294 (2003), Section 6, Question (3), author version p. 32](https://www.inf.unibz.it/~okutz/resources/metric_tocl.pdf#page=32)
- [Logics of metric spaces · journal DOI](https://doi.org/10.1145/635499.635504)
- [Kurucz, Wolter and Zakharyaschev · Modal logics for metric spaces: open problems, Problem 1](https://nms.kcl.ac.uk/agi.kurucz/publi/metric.pdf)
- [Kontchakov et al. · Spatial logic + temporal logic = ?, Theorems 1.10 and 1.11](https://nms.kcl.ac.uk/agi.kurucz/publi/st.pdf#page=27)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
