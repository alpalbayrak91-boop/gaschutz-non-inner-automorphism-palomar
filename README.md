# Gaschütz's theorem in Lean 4: non-abelian finite p-groups have non-inner p-power automorphisms

This repository contains a machine-checked Lean 4 / Mathlib proof of two statements from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/Wikipedia/NonInnerAutomorphism.lean)
(tagged `research solved` there, with `sorry` bodies):

1. **`NonInnerAutomorphism.gaschutz_non_inner_p_power_automorphism`** (Gaschütz 1966). For a prime
   $p$ and a finite non-abelian $p$-group $G$, there is an automorphism $\varphi$ of $G$ that is not
   inner and whose order in $\operatorname{Aut}(G)$ is $p^k$ for some $k$.
2. **`NonInnerAutomorphism.gaschutz_hasNonInnerAut_of_card_gt_prime`** (Gaschütz's corollary). Every
   finite $p$-group $G$ with $|G| > p$ has a non-inner automorphism.

Reference: W. Gaschütz, *Nichtabelsche p-Gruppen besitzen äussere p-Automorphismen*,
J. Algebra 4 (1966), 1–2, [doi:10.1016/0021-8693(66)90045-7](https://doi.org/10.1016/0021-8693(66)90045-7).

## Layout

| File | Content |
|---|---|
| `Challenge.lean` | `HasNonInnerAut` and the two statements, copied verbatim from formal-conjectures, with `sorry` |
| `Solution.lean` | the same declarations with complete proofs |
| `comparator.json` | Comparator configuration (both theorem names; axioms `propext`, `Quot.sound`, `Classical.choice`) |
| `formalization.yaml` | provenance, scope, automation and fidelity metadata (v0.4) |

## Proof outline

`Solution.lean` proves the stronger form used by Schmid (1976): every finite non-abelian
$p$-group has a non-inner automorphism of $p$-power order that fixes $Z(G)$ pointwise
(`gaschutz_strong`, by strong induction on $|G|$). The key step
(`nonInner_of_norm_ne_center`) takes a normal subgroup $M$ of index $p$ with $Z(G) \le M$, an
element $x \notin M$, and the norm map $N_x$ of conjugation by $x$ on $Z(M)$; if the image of
$N_x$ misses an element of $Z(G)$, that element yields a non-inner automorphism of $p$-power order
fixing $M$ pointwise, built with `extendAut_of_index_prime`. The corollary for $|G| > p$ applies
the theorem in the non-abelian case and constructs a non-identity automorphism in the abelian case.

## Checking

```
lake exe cache get
lake build
```

Palomar's Comparator check (Lean default kernel, NanoDa, con-ron) accepts `Solution` against
`Challenge` with Lean `v4.37.0-rc1` and Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`.

## Provenance

The Lean proofs were written by AI agents (Gemini and Claude) under the direction of the
maintainer and mechanically checked; no human has reviewed the proof line by line. See
`formalization.yaml`. Licence: Apache-2.0.
