import DNov.PIcod6

/-!
# §7: **`prop:piNF` (C)**, the codimensions of `𝐍(𝓕, d)`
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical Module

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- restriction to the subsets `T` with `n − |T| < m` -/
noncomputable def rhoT (n m : ℕ) : (Sub n → K) →ₗ[K] ({T : Sub n // n - T.1.card < m} → K) :=
  LinearMap.funLeft K K Subtype.val

lemma codim_NF_eq {F : Type*} [CommRing F] [Algebra K F] [Nontrivial F] {d : F} {ν : ℕ}
    (hn : 2 ≤ n) (hν : d ^ ν = 0) (hmin : ∀ e < ν, d ^ e ≠ 0) :
    codimN (NF (K := K) F d) n = finrank K (Submodule.map (rhoT (K := K) n (2 * ν)) (Vn n)) := by
  unfold codimN
  rw [finrank_map_eq_of_ker (Pn n) (evMap (NF (K := K) F d)) ((rhoT n (2 * ν)).comp (Cmap (K := K) n)),
    Submodule.map_comp, image_eq_Vn hn]
  intro f hf
  rw [evMap_zero, prop_piNF_A_nu hf hν hmin]
  constructor
  · intro h; funext T
    simp [rhoT, Cmap_apply, h T.1.1 (Finset.mem_powerset.1 T.1.2) T.2]
  · intro h T hT hc
    have := congrFun h ⟨⟨T, Finset.mem_powerset.2 hT⟩, hc⟩
    simpa [rhoT, Cmap_apply] using this

lemma codim_NF_nonnil {F : Type*} [CommRing F] [Algebra K F] [Nontrivial F] {d : F}
    (hn : 2 ≤ n) (hd : ∀ e : ℕ, d ^ e ≠ 0) :
    codimN (NF (K := K) F d) n = 2 ^ n - 2 := by
  unfold codimN
  rw [finrank_map_eq_of_ker (Pn n) (evMap (NF (K := K) F d)) (Cmap (K := K) n), image_eq_Vn hn,
    finrank_Vn (by omega)]
  intro f hf
  rw [evMap_zero, prop_piNF_A_nonnil hf hd]
  constructor
  · intro h; funext T; simp [Cmap_apply, h T.1 (Finset.mem_powerset.1 T.2)]
  · intro h T hT
    have := congrFun h ⟨T, Finset.mem_powerset.2 hT⟩
    simpa [Cmap_apply] using this

/-- number of subsets `T ⊆ [n]` with `|T| < m` -/
lemma card_small (m : ℕ) :
    ((Finset.range n).powerset.filter (fun U => U.card < m)).card =
      ∑ j ∈ Finset.range m, n.choose j := by
  have : (Finset.range n).powerset.filter (fun U => U.card < m) =
      (Finset.range m).biUnion (fun j => (Finset.range n).powersetCard j) := by
    ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨U.card, h2, h1, rfl⟩
    · rintro ⟨j, hj, h1, rfl⟩; exact ⟨h1, hj⟩
  rw [this, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ => by rw [Finset.card_powersetCard, Finset.card_range]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro U hU hU'
    exact hij ((Finset.mem_powersetCard.1 hU).2.symm.trans (Finset.mem_powersetCard.1 hU').2)

/-- number of subsets `T ⊆ [n]` with `n − |T| < m` -/
lemma card_big (m : ℕ) :
    ((Finset.range n).powerset.filter (fun T => n - T.card < m)).card =
      ∑ j ∈ Finset.range m, n.choose j := by
  rw [← card_small m]
  refine Finset.card_bij' (fun T _ => Finset.range n \ T) (fun U _ => Finset.range n \ U) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
    rw [Finset.mem_powerset] at h1
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset h1, Finset.card_range]; exact h2
  · intro U hU
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hU
    rw [Finset.mem_powerset] at h1
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset h1, Finset.card_range]
    have := Finset.card_le_card h1; rw [Finset.card_range] at this; omega
  · intro T hT
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1)
  · intro U hU
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1)

end DNov
