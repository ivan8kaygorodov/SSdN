import DNov.ThmA

/-!
# Remark `rem:lb`, uniqueness, without the classification of [lb22]

The paper deduces from the classification [lb22, Proposition 2.10] that `𝐒₂` is the unique simple
two-dimensional complex anti-pre-Lie algebra. We prove it directly:

* in a two-dimensional anti-pre-Lie algebra with `xy ≠ yx` there is a basis `c, d` with
  `cd − dc = c` (`exists_cd`);
* writing `cc = p₁c + p₂d`, `cd = q₁c + q₂d`, `dd = r₁c + r₂d`, the identity
  `x(yz) − y(xz) = (yx − xy)z` for `(c,d,c)` and `(c,d,d)` gives four polynomial equations;
* if `p₂ = q₂ = 0`, then `Kc` is a proper nonzero ideal; otherwise the equations imply that the
  right multiplications commute (`rc_of_simple`), so the algebra is anti-Novikov
  (`rem:apl` (B)), and Theorem A gives `𝐒₂`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- the commutator -/
def comm2v (μ : Mult K V) (u v : V) : V := μ u v - μ v u

lemma comm2v_add_smul (μ : Mult K V) (s t : K) (u w v : V) :
    comm2v μ (s • u + t • w) v = s • comm2v μ u v + t • comm2v μ w v := by
  simp only [comm2v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]; module

lemma comm2v_smul_right (μ : Mult K V) (s : K) (u v : V) :
    comm2v μ u (s • v) = s • comm2v μ u v := by
  simp only [comm2v, map_smul, LinearMap.smul_apply]; module

lemma comm2v_self (μ : Mult K V) (u : V) : comm2v μ u u = 0 := sub_self _

lemma comm2v_swap (μ : Mult K V) (u v : V) : comm2v μ v u = -comm2v μ u v := by
  simp [comm2v]

/-- a basis `c, d` with `cd − dc = c` -/
lemma exists_cd (h2 : finrank K V = 2) {μ : Mult K V} {x y : V} (hxy : μ x y ≠ μ y x) :
    ∃ c d : V, c ≠ 0 ∧ μ c d - μ d c = c ∧ LinearIndependent K ![c, d] := by
  set c := comm2v μ x y with hcdef
  have hc0 : c ≠ 0 := sub_ne_zero.2 hxy
  have hind : LinearIndependent K ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_contra hne
    rcases not_and_or.1 hne with hs | ht
    · have hx : x = (-(t / s)) • y := by
        have : s • x = (-t) • y := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hst
        calc x = s⁻¹ • (s • x) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
          _ = _ := by rw [this, smul_smul]; congr 1; field_simp
      apply hc0; rw [hcdef, hx]; simp only [comm2v, map_smul, LinearMap.smul_apply, sub_self]
    · have hy : y = (-(s / t)) • x := by
        have : t • y = (-s) • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hst
        calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = _ := by rw [this, smul_smul]; congr 1; field_simp
      apply hc0; rw [hcdef, hy]; simp only [comm2v, map_smul, LinearMap.smul_apply, sub_self]
  set bxy := basisOfLinearIndependentOfCardEqFinrank hind (by simp [h2])
  have hb0 : bxy 0 = x := by simp [bxy]
  have hb1 : bxy 1 = y := by simp [bxy]
  set α := bxy.repr c 0
  set β := bxy.repr c 1
  have hc : c = α • x + β • y := by
    have := bxy.sum_repr c
    rw [Fin.sum_univ_two, hb0, hb1] at this; exact this.symm
  have hcy : comm2v μ c y = α • c := by
    conv_lhs => rw [hc]
    rw [comm2v_add_smul, comm2v_self, smul_zero, add_zero]
  have hcx : comm2v μ c x = (-β) • c := by
    conv_lhs => rw [hc]
    rw [comm2v_add_smul, comm2v_self, smul_zero, zero_add, comm2v_swap, neg_smul, smul_neg]
  obtain ⟨d, hd⟩ : ∃ d, comm2v μ c d = c := by
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := by
        intro hβ; apply hc0; rw [hc, hα, hβ]; simp
      refine ⟨(-β⁻¹) • x, ?_⟩
      rw [comm2v_smul_right, hcx, smul_smul]
      rw [show -β⁻¹ * -β = (1 : K) by field_simp, one_smul]
    · refine ⟨α⁻¹ • y, ?_⟩
      rw [comm2v_smul_right, hcy, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hd0 : d ≠ 0 := by
    intro h; apply hc0; rw [← hd, h, comm2v]; simp
  refine ⟨c, d, hc0, hd, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : comm2v μ (s • c + t • d) d = s • c := by
    rw [comm2v_add_smul, hd, comm2v_self, smul_zero, add_zero]
  rw [hst, comm2v] at h1
  simp only [map_zero, LinearMap.zero_apply, sub_zero] at h1
  have hs : s = 0 := by
    by_contra hs; exact hc0 (by
      have := congrArg (fun v => s⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hs] using this.symm)
  subst hs
  rw [zero_smul, zero_add] at hst
  exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hd0⟩

/-- the main step: in a simple two-dimensional anti-pre-Lie algebra, right multiplications
commute -/
theorem rc_of_simple (h2 : finrank K V = 2) {μ : Mult K V}
    (hA : ∀ x y z, μ x (μ y z) - μ y (μ x z) = μ (μ y x - μ x y) z) (hS : IsSimple μ) :
    ∀ x y z, μ (μ x y) z = μ (μ x z) y := by
  by_cases hcomm : ∀ x y, μ x y = μ y x
  · intro x y z
    have hL : ∀ x y z, μ x (μ y z) = μ y (μ x z) := by
      intro x y z; have := hA x y z; rw [hcomm y x, sub_self, map_zero, LinearMap.zero_apply] at this
      exact sub_eq_zero.1 this
    rw [hcomm (μ x y) z, hcomm (μ x z) y, hL z x y, hL y x z, hcomm z y]
  push Not at hcomm
  obtain ⟨x0, y0, hxy⟩ := hcomm
  obtain ⟨c, d, hc0, hcd, hind⟩ := exists_cd h2 hxy
  set b := basisOfLinearIndependentOfCardEqFinrank hind (by simp [h2])
  have hb0 : b 0 = c := by simp [b]
  have hb1 : b 1 = d := by simp [b]
  have hrep : ∀ v : V, v = b.repr v 0 • c + b.repr v 1 • d := by
    intro v; have := b.sum_repr v; rw [Fin.sum_univ_two, hb0, hb1] at this; exact this.symm
  set p1 := b.repr (μ c c) 0
  set p2 := b.repr (μ c c) 1
  set q1 := b.repr (μ c d) 0
  set q2 := b.repr (μ c d) 1
  set r1 := b.repr (μ d d) 0
  set r2 := b.repr (μ d d) 1
  have hcc : μ c c = p1 • c + p2 • d := hrep _
  have hcd' : μ c d = q1 • c + q2 • d := hrep _
  have hdd : μ d d = r1 • c + r2 • d := hrep _
  have hdc' : μ d c = μ c d - c := by linear_combination (norm := module) (-1 : K) • hcd
  have hdc : μ d c = (q1 - 1) • c + q2 • d := by rw [hdc', hcd']; module
  have hpair := LinearIndependent.pair_iff.1 hind
  -- the four equations
  have e1 := hA c d c
  have e2 := hA c d d
  rw [show μ d c - μ c d = -c from by rw [← neg_sub, hcd]] at e1 e2
  simp only [hcc, hcd', hdd, hdc, map_add, map_smul, map_neg, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.neg_apply] at e1 e2
  obtain ⟨E0, E1⟩ := hpair (p1 - p2 * r1 + q1 * q2) (-p1 * q2 + p2 * q1 - p2 * r2 + q2 ^ 2)
    (by linear_combination (norm := module) e1)
  obtain ⟨E2, E3⟩ := hpair (p1 * r1 - q1 ^ 2 + q1 * r2 + 2 * q1 - q2 * r1)
    (p2 * r1 - q1 * q2 + q2) (by linear_combination (norm := module) e2)
  -- `Kc` is not an ideal
  have hnid : p2 ≠ 0 ∨ q2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hp2, hq2⟩ := hcon
    have hI : IsIdeal μ (K ∙ c) := by
      intro v w hw
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [hrep v]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hcc, hcd', hdc, hp2,
        hq2, zero_smul, add_zero]
      constructor
      · exact Submodule.mem_span_singleton.2 ⟨t * (b.repr v 0 * p1 + b.repr v 1 * (q1 - 1)), by module⟩
      · exact Submodule.mem_span_singleton.2 ⟨t * (b.repr v 0 * p1 + b.repr v 1 * q1), by module⟩
    rcases hS.2 _ hI with h | h
    · exact hc0 (by rw [Submodule.span_singleton_eq_bot] at h; exact h)
    · have hdm : d ∈ K ∙ c := h ▸ Submodule.mem_top
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hdm
      have := hpair t (-1) (by rw [ht]; module)
      exact absurd this.2 (by norm_num)
  have hqr : q1 + r2 = 0 := by
    rcases hnid with hp | hq
    · have : p2 * (q1 + r2) = 0 := by linear_combination (q1 - 1) * E1 + p2 * E2 + (q2 - p1) * E3
      exact (mul_eq_zero.1 this).resolve_left hp
    · have : q2 * (q1 + r2) = 0 := by linear_combination r1 * E1 + q2 * E2 + (r2 - q1) * E3
      exact (mul_eq_zero.1 this).resolve_left hq
  -- right commutativity on the basis
  have F0 : μ (μ c c) d = μ (μ c d) c := by
    simp only [hcc, hcd', hdd, hdc, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    linear_combination (norm := module) E3 • c - E1 • d
  have F1 : μ (μ d c) d = μ (μ d d) c := by
    simp only [hcc, hcd', hdd, hdc, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    linear_combination (norm := module) (hqr - E2) • c - E3 • d
  intro x y z
  rw [hrep x, hrep y, hrep z]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module)
    (b.repr x 0 * (b.repr y 0 * b.repr z 1 - b.repr y 1 * b.repr z 0)) • F0 +
    (b.repr x 1 * (b.repr y 0 * b.repr z 1 - b.repr y 1 * b.repr z 0)) • F1

/-- **Remark `rem:lb`**, uniqueness (proved without [lb22]): every simple two-dimensional anti-pre-Lie
algebra over an algebraically closed field is isomorphic to `𝐒₂` -/
theorem rem_lb_unique [IsAlgClosed K] [CharZero K] [FiniteDimensional K V] (h2 : finrank K V = 2) {μ : Mult K V}
    (hA : IsAntiPreLie μ) (hS : IsSimple μ) : Isom μ (S2 (K := K)) := by
  have hrc := rc_of_simple h2 hA.1 hS
  have hN : IsDNov (-1 : K) μ := (rem_apl_B μ).2 ⟨hA, hrc⟩
  rcases thm_A_alg hN hS with h1 | ⟨_, h⟩
  · have := (h1 : Nonempty (MIso μ (mulK K))).some.e.finrank_eq
    rw [h2, Module.finrank_self] at this; omega
  · exact h

end DNov
