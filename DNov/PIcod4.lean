import DNov.PIcod3

/-!
# §7: dimensions — `dim 𝒱_n = 2^n − 2` and the codimensions of `𝐍(𝓕, d)` (`prop:piNF` (C))

The multilinear component of degree `n` of the relatively free algebra of the variety generated
by an algebra `𝔄` is `P_n / Id_n(𝔄)` (`relFree`); its dimension is the codimension `c_n(𝔄)`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical Module

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- `dim 𝒱_n = 2^n − 2` -/
theorem finrank_Vn (hn : 1 ≤ n) : finrank K (Vn (K := K) n) = 2 ^ n - 2 := by
  let top : Sub n := ⟨Finset.range n, Finset.mem_powerset_self _⟩
  let emp : Sub n := ⟨∅, Finset.empty_mem_powerset _⟩
  have hte : top ≠ emp := fun h => by
    have := congrArg (fun T : Sub n => T.1.card) h; simp [top, emp] at this; omega
  let Lf : (Sub n → K) →ₗ[K] K × K :=
    LinearMap.prod (LinearMap.proj top) (∑ T, (-1 : K) ^ T.1.card • LinearMap.proj T)
  have hLf : ∀ φ, Lf φ = (φ top, ∑ T, (-1 : K) ^ T.1.card * φ T) := fun φ =>
    Prod.ext rfl (by simp [Lf, LinearMap.sum_apply])
  have hker : LinearMap.ker Lf = Vn n := by
    ext φ; rw [LinearMap.mem_ker, hLf, Prod.mk_eq_zero]; exact Iff.rfl
  have hsurj : Function.Surjective Lf := by
    rintro ⟨a, b⟩
    refine ⟨Pi.single top a + Pi.single emp (b - (-1) ^ n * a), ?_⟩
    rw [hLf]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have s1 : ∀ (S : Sub n) (c : K), ∑ T : Sub n, (-1 : K) ^ T.1.card * (Pi.single S c : Sub n → K) T =
        (-1) ^ S.1.card * c := by
      intro S c
      rw [Finset.sum_eq_single S (fun T _ hT => by rw [Pi.single_eq_of_ne hT, mul_zero]) (by simp),
        Pi.single_eq_same]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hte, add_zero, s1, s1]
    simp only [top, emp, Finset.card_range, Finset.card_empty, pow_zero, one_mul]
    ext <;> simp
  have := LinearMap.finrank_range_add_finrank_ker Lf
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_powerset,
    Finset.card_range] at this
  omega

end DNov
