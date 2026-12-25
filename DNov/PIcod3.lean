import DNov.PIcod2

/-!
# §7: `C(P_n) = 𝒱_n` (the image of `f ↦ (C_T(f))_T`)
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- `ε_{S∖h} + ε_S` (or `0` for `S = ∅, [n]`) -/
noncomputable def gS (n : ℕ) (S : Sub n) : Sub n → K :=
  if h : S.1.Nonempty ∧ (Finset.range n \ S.1).Nonempty then
    Cmap (K := K) n (Finsupp.single (wS S.1 h.1 h.2) 1) else 0

lemma gS_mem (S : Sub n) : gS (K := K) n S ∈ Submodule.map (Cmap (K := K) n) (Pn n) := by
  unfold gS; split_ifs with h
  · exact eS_mem (Finset.mem_powerset.1 S.2) h.1 h.2
  · exact Submodule.zero_mem _

lemma gS_apply_ne (S T : Sub n) (h1 : T.1 ≠ S.1) (h2 : T.1.card ≠ S.1.card - 1) :
    gS (K := K) n S T = 0 := by
  unfold gS; split_ifs with h
  · rw [eS_apply (Finset.mem_powerset.1 S.2) h.1 h.2, if_neg]
    rintro (e | e)
    · exact h1 e
    · apply h2; rw [e, Finset.card_erase_of_mem (S.1.min'_mem h.1)]
  · rfl

lemma gS_apply_self (S : Sub n) (h : S.1.Nonempty ∧ (Finset.range n \ S.1).Nonempty) :
    gS (K := K) n S S = 1 := by
  unfold gS; rw [dif_pos h, eS_apply (Finset.mem_powerset.1 S.2) h.1 h.2, if_pos (Or.inl rfl)]

theorem image_eq_Vn (hn : 2 ≤ n) : Submodule.map (Cmap (K := K) n) (Pn n) = Vn n := by
  refine le_antisymm (map_le_Vn hn) ?_
  set M := Submodule.map (Cmap (K := K) n) (Pn n)
  have hcard : ∀ T : Sub n, T.1.card ≤ n := fun T => by
    simpa using Finset.card_le_card (Finset.mem_powerset.1 T.2)
  let top : Sub n := ⟨Finset.range n, Finset.mem_powerset_self _⟩
  have key : ∀ k, ∀ φ ∈ Vn (K := K) n, (∀ T : Sub n, k < T.1.card → φ T = 0) → φ ∈ M := by
    intro k
    induction k with
    | zero =>
      intro φ hφ hsupp
      have hzero : φ = 0 := by
        have h0 := hφ.2
        let emp : Sub n := ⟨∅, Finset.empty_mem_powerset _⟩
        rw [Finset.sum_eq_single emp (fun T _ hT => by
            rw [hsupp T (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2
              (fun e => hT (Subtype.ext e)))), mul_zero])
          (by simp)] at h0
        simp [emp] at h0
        funext T
        by_cases hT : T.1 = ∅
        · rw [show T = emp from Subtype.ext hT]; exact h0
        · exact hsupp T (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT))
      rw [hzero]; exact M.zero_mem
    | succ k ih =>
      intro φ hφ hsupp
      let A := Finset.univ.filter (fun S : Sub n => S.1.card = k + 1 ∧ S.1 ≠ Finset.range n)
      let ψ := ∑ S ∈ A, φ S • gS (K := K) n S
      have hψM : ψ ∈ M := M.sum_mem fun S _ => M.smul_mem _ (gS_mem S)
      have hψV : ψ ∈ Vn (K := K) n := map_le_Vn hn hψM
      have hA : ∀ S ∈ A, S.1.Nonempty ∧ (Finset.range n \ S.1).Nonempty := by
        intro S hS
        obtain ⟨hc, hne⟩ := (Finset.mem_filter.1 hS).2
        refine ⟨Finset.card_pos.1 (by omega), ?_⟩
        rw [Finset.sdiff_nonempty]
        exact fun h => hne (Finset.Subset.antisymm (Finset.mem_powerset.1 S.2) h)
      have hrest : ∀ T : Sub n, k < T.1.card → (φ - ψ) T = 0 := by
        intro T hT
        rw [Pi.sub_apply, show ψ T = ∑ S ∈ A, φ S • gS (K := K) n S T from Finset.sum_apply _ _ _]
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hTk : T.1.card = k + 1
        · by_cases htop : T.1 = Finset.range n
          · rw [show T = top from Subtype.ext htop, hφ.1, Finset.sum_eq_zero, sub_zero]
            intro S hS
            have hS' := (Finset.mem_filter.1 hS).2
            rw [gS_apply_ne S top (fun e => hS'.2 e.symm) (by
              have e1 : n = k + 1 := by rw [← hTk, htop, Finset.card_range]
              rw [show top.1 = Finset.range n from rfl, Finset.card_range, hS'.1]; omega), mul_zero]
          · have hTA : T ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hTk, htop⟩
            rw [Finset.sum_eq_single T, gS_apply_self T (hA T hTA), mul_one, sub_self]
            · intro S hS hST
              have hS' := (Finset.mem_filter.1 hS).2
              rw [gS_apply_ne S T (fun e => hST (Subtype.ext e).symm) (by omega), mul_zero]
            · intro h; exact absurd hTA h
        · have hT2 : k + 1 < T.1.card := by omega
          rw [hsupp T hT2, Finset.sum_eq_zero, sub_zero]
          intro S hS
          have hS' := (Finset.mem_filter.1 hS).2
          rw [gS_apply_ne S T (fun e => by rw [e] at hT2; omega) (by omega), mul_zero]
      have := ih (φ - ψ) (Submodule.sub_mem _ hφ hψV) hrest
      have h2 := M.add_mem this hψM
      rwa [sub_add_cancel] at h2
  intro φ hφ
  exact key n φ hφ fun T hT => absurd hT (not_lt.2 (hcard T))

end DNov
