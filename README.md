# Two layers suffice for near and far modalities with binary rational thresholds

[Zenodo DOI](https://doi.org/10.5281/zenodo.25741629)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Kutz et al., Section 6, Question (3)](https://www.inf.unibz.it/~okutz/resources/metric_tocl.pdf#page=32). Satisfiability for MS# with binary nonnegative rational thresholds is ExpTime-complete over metric and directed triangular spaces. This includes nominals and strict and exact named comparisons. The NExpTime upper bounds without triangles already follow from their Theorem 5.1. This refines their existing copying technique (§4.2 and §5, Step 4; originally two copies in the metric construction and three in the directed one) using polynomial-width binary distance-to-set records and scalar-separator elimination. The two-layer construction in the metric case itself is not a new claim.

[Kutz 等，§6 第 (3) 问](https://www.inf.unibz.it/~okutz/resources/metric_tocl.pdf#page=32)。二进制非负有理阈值 MS# 在度量及有向三角距离空间上的可满足性为 ExpTime 完全，包含单点、具名严格比较及等式。无三角约束的两类已有原文定理 5.1 的 NExpTime 上界。本工作改进原文已有的复制技术（§4.2 与 §5 的 Step 4，原度量构造使用双副本，有向构造使用三副本），采用多项式位宽的二进制集距离记录与标量分隔消除法；不将度量情形的双层构造本身主张为新成果。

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
