import DNov.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotient algebras `𝔄/𝓘`

* `quotMult μ I hI` — the multiplication on `V ⧸ I` for an ideal `I`;
* `quotMult_mk` — `x̄ ȳ = (xy)‾`;
* `isDNov_quot` — quotients of `δ`-Novikov algebras are `δ`-Novikov;
* `ideal_comap_quot` — preimages of ideals of `𝔄/𝓘` are ideals of `𝔄` containing `𝓘`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {μ : Mult K V}

/-- left multiplication induced on the quotient -/
def quotL (μ : Mult K V) (I : Submodule K V) (hI : IsIdeal μ I) : V →ₗ[K] (V ⧸ I) →ₗ[K] (V ⧸ I) where
  toFun x := I.mapQ I (μ x) (fun y hy => (hI x y hy).1)
  map_add' a b := by ext y; simp
  map_smul' c a := by ext y; simp

/-- the quotient multiplication -/
def quotMult (μ : Mult K V) (I : Submodule K V) (hI : IsIdeal μ I) : Mult K (V ⧸ I) :=
  I.liftQ (quotL μ I hI) (fun x hx => by
    rw [LinearMap.mem_ker]; ext y
    simp only [quotL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero I).2 (hI y x hx).2)

variable (I : Submodule K V) (hI : IsIdeal μ I)

@[simp] lemma quotMult_mk (x y : V) :
    quotMult μ I hI (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (μ x y) := by
  simp [quotMult, quotL]

theorem isDNov_quot {δ : K} (h : IsDNov δ μ) : IsDNov δ (quotMult μ I hI) := by
  constructor
  · intro x y z
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    induction z using Submodule.Quotient.induction_on
    simp only [quotMult_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
    rw [h.1]
  · intro x y z
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    induction z using Submodule.Quotient.induction_on
    simp only [quotMult_mk]
    rw [h.2]

theorem ideal_comap_quot {J : Submodule K (V ⧸ I)} (hJ : IsIdeal (quotMult μ I hI) J) :
    IsIdeal μ (J.comap I.mkQ) ∧ I ≤ J.comap I.mkQ := by
  refine ⟨fun x y hy => ?_, fun x hx => ?_⟩
  · have := hJ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) hy
    simp only [quotMult_mk] at this
    exact this
  · simp [(Submodule.Quotient.mk_eq_zero I).2 hx]

end DNov
