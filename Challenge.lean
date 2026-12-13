module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Gaschütz's theorem on non-inner automorphisms of finite $p$-groups

Wolfgang Gaschütz (1966) proved that every non-abelian finite $p$-group $G$ admits a non-inner
automorphism whose order is a power of $p$, and deduced that every finite $p$-group of order
greater than $p$ has a non-inner (outer) automorphism.

The definition and both statements are copied verbatim from
`FormalConjectures/Wikipedia/NonInnerAutomorphism.lean` in `google-deepmind/formal-conjectures`
(commit `8d74a57aadafa82413b97f04af34c2b363427eef`), where they are tagged `research solved`.

*Reference:* W. Gaschütz, *Nichtabelsche $p$-Gruppen besitzen äussere $p$-Automorphismen*,
J. Algebra **4** (1966), 1–2.
-/

@[expose] public section

namespace NonInnerAutomorphism

/-- Predicate that a group $G$ admits an automorphism outside $\operatorname{Inn}(G)$. -/
def HasNonInnerAut (G : Type*) [Group G] : Prop :=
  ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range

/-- **Gaschütz's Theorem** (1966): Every non-abelian finite $p$-group $G$ admits a non-inner
automorphism whose order in $\operatorname{Aut}(G)$ is a power of $p$. -/
theorem gaschutz_non_inner_p_power_automorphism
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ ∃ k : ℕ, orderOf φ = p ^ k := by
  sorry

/-- **Gaschütz's Outer Automorphism Corollary** (1966): Every finite $p$-group $G$ of cardinality
$|G| > p$ admits a non-inner automorphism. -/
theorem gaschutz_hasNonInnerAut_of_card_gt_prime
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hcard : p < Nat.card G) :
    HasNonInnerAut G := by
  sorry

end NonInnerAutomorphism
