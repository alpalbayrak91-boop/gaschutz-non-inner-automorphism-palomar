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
$p$-group $G$ has a non-inner automorphism of $p$-power order that fixes $Z(G)$ pointwise
(`gaschutz_strong`, by strong induction on $|G|$).

### Core norm and difference-map lemma (`nonInner_of_norm_ne_center`)

Let $M \trianglelefteq G$ be a normal subgroup of index $p$ with $Z(G) \le M$, and pick
$x \in G \setminus M$. Conjugation by $x^{-1}$ restricts to an automorphism $\tau(a) = x^{-1} a x$
(`conjInvOnCenter`) of the abelian group $Z(M)$ with $\tau^p = \mathrm{id}$
(`conjInvOnCenter_iter_p`, as $x^p \in M$ commutes with $Z(M)$). This defines two endomorphisms of
$Z(M)$:

- the difference map $\delta(a) = \tau(a) a^{-1} = x^{-1} a x a^{-1}$ (`diffMap`),
- the norm map $N_x(a) = \prod_{j=0}^{p-1} \tau^j(a)$ (`normMap`).

Since $G = \langle M, x \rangle$ and every $a \in Z(M)$ already centralizes $M$, we have
$\delta(a) = 1 \iff x^{-1} a x = a \iff a \in Z(G)$, so $\ker(\delta) = Z(G)$. Moreover, $\tau$
fixes every norm value (`conjInvOnCenter_normMap`), giving $\operatorname{im}(N_x) \le \ker(\delta) = Z(G)$,
and telescoping gives $\operatorname{im}(\delta) \le \ker(N_x)$ (`diffMap_range_le_normMap_ker`).

1. **Choosing $c \in \ker(N_x) \setminus \operatorname{im}(\delta)$ from a proper norm image.**
   Suppose $N_x(Z(M)) \ne Z(G)$. Then $\operatorname{im}(N_x) < \ker(\delta)$ strictly, so
   $|\operatorname{im}(N_x)| < |\ker(\delta)|$. Applying the first isomorphism theorem
   (`Subgroup.index_mul_card` and `QuotientGroup.quotientKerEquivRange`) to both $\delta$ and $N_x$
   on the finite group $Z(M)$ yields
   $$|\ker(\delta)| \cdot |\operatorname{im}(\delta)| = |Z(M)| = |\ker(N_x)| \cdot |\operatorname{im}(N_x)|.$$
   Because $|\operatorname{im}(N_x)| < |\ker(\delta)|$, it follows that
   $|\operatorname{im}(\delta)| < |\ker(N_x)|$. Combined with
   $\operatorname{im}(\delta) \le \ker(N_x)$, this inclusion is strict, providing an element
   $c \in \ker(N_x) \setminus \operatorname{im}(\delta)$.
2. **Why $x \mapsto xc$ defines a non-inner $p$-power automorphism fixing $Z(G)$.**
   For every $d \in \ker(N_x) \le Z(M)$, we have $xd \notin M$, conjugation by $xd$ agrees with
   conjugation by $x$ on $M$ (as $d \in Z(M)$), and $(xd)^p = x^p N_x(d) = x^p$
   (`mul_pow_eq_pow_mul_norm`). Hence `extendAut_of_index_prime` extends $\mathrm{id}_M$ uniquely to
   an automorphism $\Phi(d) \in \operatorname{Aut}(G)$ with $\Phi(d)(x) = xd$ that fixes $M$ (and
   thus $Z(G) \le M$) pointwise. The map $d \mapsto \Phi(d)$ is a group homomorphism
   $\ker(N_x) \to \operatorname{Aut}(G)$; since $\ker(N_x)$ is a finite $p$-group, the order of
   $\Phi(c)$ divides $\operatorname{ord}(c)$ and is a $p$-power. Finally, $\Phi(c)$ cannot be inner:
   if $\Phi(c) = \operatorname{conj}_g$ for some $g \in G$, then $g$ centralizes $M$ (because
   $\Phi(c)|_M = \mathrm{id}_M$). If $g \notin M$, then $G = \langle M, g \rangle$ would force
   $g \in Z(G) \le M$, a contradiction; thus $g \in Z(M)$. Evaluating at $x$ gives
   $g x g^{-1} = xc$, i.e., $\delta(g) = x^{-1} g x g^{-1} = c$, contradicting
   $c \notin \operatorname{im}(\delta)$.

### The three induction branches in `gaschutz_strong`

1. **Branch 1: Some normal index-$p$ subgroup $M \trianglelefteq G$ does not contain $Z(G)$.**
   Pick $z \in Z(G) \setminus M$. Since $G = \langle M, z \rangle$ is non-abelian and $z$ is
   central, $M$ is a smaller non-abelian $p$-group. The induction hypothesis yields a non-inner
   $p$-power automorphism $\psi \in \operatorname{Aut}(M)$ fixing $Z(M)$ pointwise. Because
   $z^p \in M \cap Z(G) \le Z(M)$, we have $\psi(z^p) = z^p$, so `extendAut_of_index_prime` extends
   $\psi$ to $\varphi \in \operatorname{Aut}(G)$ with $\varphi(z) = z$. Then $\varphi$ fixes $Z(G)$
   pointwise, has $p$-power order dividing $\operatorname{ord}(\psi)$, and is non-inner since every
   inner automorphism $\operatorname{conj}_{m z^i}$ restricts on $M$ to
   $\operatorname{conj}_m \in \operatorname{Inn}(M) \not\ni \psi$.
2. **Branch 2: Every normal index-$p$ subgroup contains $Z(G)$, and some such $M$ is non-abelian.**
   Pick $x \in G \setminus M$. If $N_x(Z(M)) \ne Z(G)$, `nonInner_of_norm_ne_center` finishes
   immediately. Otherwise $N_x(Z(M)) = Z(G)$, and the proof proceeds in six steps:
   - $Z(G) < Z(M)$ strictly (otherwise $N_x(a) = a^p$ on $Z(G)$, contradicting
     `exists_not_pow_of_pgroup` for the nontrivial finite $p$-group $Z(G)$).
   - In $\operatorname{Aut}(M)$, let $C = \{\beta \in \operatorname{Aut}(M) : \beta|_{Z(M)} = \mathrm{id}\}$
     (normal in $\operatorname{Aut}(M)$) and let $D = \operatorname{im}(\operatorname{conj}_M : G \to \operatorname{Aut}(M))$.
     Any $g \in G$ centralizing $Z(M)$ must lie in $M$ (else $G = \langle M, g \rangle$ forces
     $Z(M) \le Z(G)$), so $C \cap D = \operatorname{Inn}(M)$.
   - By the induction hypothesis on $M$, there is $\psi_0 \in C \setminus \operatorname{Inn}(M)$ of
     $p$-power order, so $P_0 = \langle \psi_0 \rangle \vee \operatorname{Inn}(M) \le C$ is a
     $p$-group strictly containing $\operatorname{Inn}(M)$.
   - Extending the $p$-subgroup $D$ to a Sylow $p$-subgroup $S$ of $H = C \vee D$ and setting
     $P_C = S \cap C$, normality of $C$ in $H$ implies $[C : P_C] \mid [H : S]$ is coprime to $p$,
     so $|P_0| \mid |P_C|$ and $\operatorname{Inn}(M) < P_C$.
   - Conjugation by the $p$-group $D$ acts on the nontrivial finite $p$-group
     $P_C / \operatorname{Inn}(M)$; by the fixed-point congruence (`card_modEq_card_fixedPoints`),
     there is $\alpha \in P_C \setminus \operatorname{Inn}(M)$ (hence $\alpha \notin D$) whose coset
     is fixed by $D$. For $\sigma = \operatorname{conj}_M(x)$, this gives
     $\alpha \sigma \alpha^{-1} \sigma^{-1} = \operatorname{conj}_{m_0}$ for some $m_0 \in M$, so
     $y_0 = m_0 x \notin M$ satisfies $\alpha(x m x^{-1}) = y_0 \alpha(m) y_0^{-1}$ for all
     $m \in M$.
   - The element $z = (y_0^p)^{-1} \alpha(x^p)$ lies in $Z(G)$. By surjectivity of
     $N_x : Z(M) \to Z(G)$, pick $c \in Z(M)$ with $N_x(c) = z$. Since $m_0 \in M$ commutes with
     $Z(M)$, $N_{y_0}(c) = N_x(c) = z$, so $y = y_0 c \notin M$ satisfies
     $y^p = y_0^p N_{y_0}(c) = \alpha(x^p)$ while inducing the same conjugation on $M$ as $y_0$.
     Thus `extendAut_of_index_prime` extends $\alpha$ to $\varphi_{\mathrm{raw}} \in \operatorname{Aut}(G)$.
     Taking its $p$-part $\varphi = \varphi_{\mathrm{raw}}^r$ (`exists_p_part_pow`, $p \nmid r$)
     yields a $p$-power automorphism fixing $Z(G)$ pointwise; it is non-inner because
     $\varphi \in \operatorname{Inn}(G)$ would give $\alpha^r \in D$, which forces $\alpha \in D$
     since $\operatorname{ord}(\alpha)$ is a $p$-power coprime to $r$.
3. **Branch 3: Every normal index-$p$ subgroup is abelian and contains $Z(G)$.**
   Take a normal index-$p$ subgroup $M_1$, pick $b \in G \setminus M_1$, and embed the abelian
   proper subgroup $\langle b, Z(G) \rangle$ in a second normal index-$p$ subgroup $M_2$
   (`exists_normal_index_prime_ge`). Then $M_1 \vee M_2 = G$ and $M_1 \cap M_2 = Z(G)$, so every
   normal index-$p$ subgroup $M$ has $[M : Z(G)] = p$. Picking $a \in M_1 \setminus M_2$, the
   commutator $c = [a, b]$ lies in $Z(G)$ and has order $p$, every commutator in $G$ lies in $Z(G)$
   with order dividing $p$, and on any normal index-$p$ subgroup $M$ with $x \notin M$,
   $N_x(m) = m^p [m, x]^{p(p-1)/2}$. Let $Z^p = \{z^p : z \in Z(G)\} < Z(G)$, with
   $[Z(G) : Z^p] = p^e$ ($e \ge 1$). Every subcase constructs $(M, x \notin M)$ with
   $N_x(M) \ne Z(G)$ and finishes via `nonInner_of_norm_ne_center`:
   - If $e \ge 2$, then $M_1 = \langle Z(G), a \rangle$ gives
     $N_b(M_1) \le Z^p \vee \langle N_b(a) \rangle$, whose image in $Z(G)/Z^p$ has size at most
     $p < p^e$, so $N_b(M_1) \ne Z(G)$.
   - If $e = 1$, finding a normal index-$p$ subgroup $M = \langle Z(G), u \rangle$ and $x \notin M$
     with $N_x(u) \in Z^p$ forces $N_x(M) \le Z^p < Z(G)$:
     - For odd $p$, $p \mid \frac{p(p-1)}{2}$ so $N_x(m) = m^p$. If $a^p \in Z^p$ we use $(M_1, b)$;
       if $b^p \in Z^p$ we use $(M_2, a)$; otherwise $a^p, b^p$ generate the cyclic group
       $Z(G)/Z^p$ of order $p$, so some $k \in \{0, \dots, p-1\}$ satisfies $a^p (b^p)^k \in Z^p$,
       and $(M_3, b)$ with $M_3 = \langle Z(G), a b^k \rangle$ satisfies
       $N_b(a b^k) = (a b^k)^p = a^p (b^p)^k \in Z^p$.
     - For $p = 2$, $N_x(m) = m^2 [m, x]$. Splitting on $c \in Z^2$ vs. $c \notin Z^2$ and
       $a^2, b^2 \in Z^2$ selects a witness among $(M_1, b)$ (using $N_b(a) = a^2 c$), $(M_2, a)$
       (using $N_a(b) = b^2 c$), and $(M_3 = \langle Z(G), ab \rangle, b)$ (using
       $N_b(ab) = (ab)^2 [ab, b] = a^2 b^2$).

### Corollary (`gaschutz_hasNonInnerAut_of_card_gt_prime`)

For non-abelian $G$, the corollary follows immediately from
`gaschutz_non_inner_p_power_automorphism`. For abelian $G$ with $|G| > p$, every inner automorphism
is the identity, so any non-identity automorphism suffices: inversion $g \mapsto g^{-1}$ if some
$g \in G$ has $g^2 \ne 1$, and otherwise ($p = 2$, exponent $2$, $|G| \ge 4$) the involutive
automorphism obtained by decomposing $G = M_1 \times \langle a \rangle$ and
$M_1 = K \times \langle b \rangle$ via `exists_normal_index_prime` and swapping $a \leftrightarrow b$
while fixing $K$.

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
