import DNov.PIcod7

/-!
# §7: **`prop:piNF` (C)**: `c_n(𝐍(𝓕,d))`
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical Module

universe u

variable {K : Type u} [Field K] {n : ℕ}

lemma card_T (m : ℕ) : Fintype.card {T : Sub n // n - T.1.card < m} =
    ∑ j ∈ Finset.range m, n.choose j := by
  rw [Fintype.card_subtype, ← card_big m]
  refine Finset.card_bij (fun T _ => T.1) (fun T hT => ?_) (fun a _ b _ h => Subtype.ext h)
    (fun T hT => ?_)
  · exact Finset.mem_filter.2 ⟨T.2, (Finset.mem_filter.1 hT).2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
    exact ⟨⟨T, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩

lemma finrank_rho_small {m : ℕ} (hn : 1 ≤ n) (h : n < m) :
    finrank K (Submodule.map (rhoT (K := K) n m) (Vn n)) = 2 ^ n - 2 := by
  have hinj : Function.Injective (rhoT (K := K) n m) :=
    LinearMap.funLeft_injective_of_surjective _ _ _ fun T => ⟨⟨T, by omega⟩, rfl⟩
  rw [← (Submodule.equivMapOfInjective _ hinj (Vn n)).finrank_eq, finrank_Vn hn]

lemma finrank_rho_big {m : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    finrank K (Submodule.map (rhoT (K := K) n m) (Vn n)) = (∑ j ∈ Finset.range m, n.choose j) - 1 := by
  let top : Sub n := ⟨Finset.range n, Finset.mem_powerset_self _⟩
  let emp : Sub n := ⟨∅, Finset.empty_mem_powerset _⟩
  let top' : {T : Sub n // n - T.1.card < m} := ⟨top, by simp [top]; omega⟩
  have hemp : ¬ (n - emp.1.card < m) := by simp [emp]; omega
  let pr : ({T : Sub n // n - T.1.card < m} → K) →ₗ[K] K := LinearMap.proj top'
  have heq : Submodule.map (rhoT (K := K) n m) (Vn n) = LinearMap.ker pr := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hφ.1
    · intro ψ hψ
      rw [LinearMap.mem_ker] at hψ
      let c : K := -∑ T, (-1 : K) ^ T.1.1.card * ψ T
      let φ : Sub n → K := fun T => if hT : n - T.1.card < m then ψ ⟨T, hT⟩ else
        (if T = emp then c else 0)
      refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
      · show φ top = 0
        simp only [φ]; rw [dif_pos top'.2]; exact (show ψ top' = 0 from hψ)
      · rw [← Fintype.sum_subtype_add_sum_subtype (fun T : Sub n => n - T.1.card < m)]
        have h1 : ∑ T : {T : Sub n // n - T.1.card < m}, (-1 : K) ^ T.1.1.card * φ T.1 =
            ∑ T, (-1 : K) ^ T.1.1.card * ψ T :=
          Finset.sum_congr rfl fun T _ => by simp only [φ, dif_pos T.2]
        have h2 : ∑ T : {T : Sub n // ¬ (n - T.1.card < m)}, (-1 : K) ^ T.1.1.card * φ T.1 = c := by
          rw [Finset.sum_eq_single ⟨emp, hemp⟩]
          · simp only [φ, dif_neg hemp, if_pos rfl]
            simp [emp]
          · intro T _ hT
            simp only [φ, dif_neg T.2]
            rw [if_neg (fun e => hT (Subtype.ext e)), mul_zero]
          · simp
        rw [h1, h2]; simp [c]
      · funext T; simp [rhoT, φ, T.2]
  rw [heq]
  have hs : Function.Surjective pr := fun a => ⟨fun _ => a, rfl⟩
  have := LinearMap.finrank_range_add_finrank_ker pr
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, card_T] at this
  omega

/-- **Proposition `prop:piNF` (C)**, the dimension statement: for `d` nilpotent of index `ν ≥ 1`
the multilinear component of degree `n ≥ 2` of the relatively free algebra of the variety generated
by `𝐍(𝓕,d)` has dimension `2^n − 2` if `n < 2ν` and `∑_{i=0}^{2ν−1} C(n,i) − 1` if `n ≥ 2ν` -/
theorem prop_piNF_C_codim {F : Type*} [CommRing F] [Algebra K F] [Nontrivial F] {d : F} {ν : ℕ}
    (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hν : d ^ ν = 0) (hmin : ∀ e < ν, d ^ e ≠ 0) :
    codimN (NF (K := K) F d) n =
      if n < 2 * ν then 2 ^ n - 2 else (∑ i ∈ Finset.range (2 * ν), n.choose i) - 1 := by
  rw [codim_NF_eq hn hν hmin]
  split_ifs with h
  · exact finrank_rho_small (by omega) h
  · exact finrank_rho_big (by omega) (by omega)

end DNov
