import DNov.PI

/-!
# §7: combinatorics of `T_w`, `T'_w`, `σ(w)`, `p(w)`, `q(w)`

`T_w = {k : m_k(w) odd}`, `T'_w` = `T_w` with `h(w)` added or removed, `σ(w) = T_w \ {h(w)}`;
`p(w) = (n − 1 − |T_w|)/2`, `q(w) = (n − |T'_w|)/2`, `{T_w, T'_w} = {σ(w), σ(w) ∪ {h(w)}}`.
-/

set_option linter.unusedSectionVars false

namespace DNov

namespace Tr

open Classical

/-- `T_w` -/
noncomputable def Tw (w : Tr) : Finset ℕ := (vars w).filter fun k => Odd (mm w k)
/-- `T'_w` -/
noncomputable def Tw' (w : Tr) : Finset ℕ :=
  (vars w).filter fun k => Odd (mm w k + if k = hd w then 1 else 0)
/-- `σ(w)` -/
noncomputable def sig (w : Tr) : Finset ℕ := (vars w).filter fun k => k ≠ hd w ∧ Odd (mm w k)

lemma vars_ne : ∀ w : Tr, (vars w).card ≥ 1
  | leaf k => by simp [vars]
  | node u v => by
    simp only [vars]
    exact (vars_ne u).trans (Finset.card_le_card Finset.subset_union_left)

/-- `∑_k m_k(w) = n − 1` -/
lemma sum_mm : ∀ w : Tr, ML w → ∑ k ∈ vars w, mm w k + 1 = (vars w).card
  | leaf k, _ => by simp [vars, mm]
  | node u v, ⟨hu, hv, hd'⟩ => by
    have e1 := sum_mm u hu; have e2 := sum_mm v hv
    rw [vars, Finset.sum_union hd', Finset.card_union_of_disjoint hd']
    have h1 : ∑ k ∈ vars v, mm (node u v) k = ∑ k ∈ vars v, mm v k :=
      Finset.sum_congr rfl fun k hk => mm_node_v hd' hk
    have h2 : ∑ k ∈ vars u, mm (node u v) k = ∑ k ∈ vars u, mm u k + 1 := by
      rw [Finset.sum_congr rfl fun k hk => mm_node_u hd' hk, Finset.sum_add_distrib,
        Finset.sum_ite_eq' (vars u) (hd u), if_pos (hd_mem u)]
    rw [h1, h2]; have := vars_ne v; omega

/-- `2p(w) + |T_w| + 1 = n` -/
lemma pp_card : ∀ w : Tr, ML w → 2 * pp w + (Tw w).card + 1 = (vars w).card := by
  intro w hw
  have e := sum_mm w hw
  have : ∑ k ∈ vars w, mm w k = 2 * pp w + (Tw w).card := by
    rw [pp, Finset.mul_sum, Tw, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · obtain ⟨j, hj⟩ := h; omega
    · rw [Nat.not_odd_iff_even] at h; obtain ⟨j, hj⟩ := h; omega
  omega

lemma Tw'_card (w : Tr) : (Odd (mm w (hd w)) → (Tw' w).card + 1 = (Tw w).card) ∧
    (¬Odd (mm w (hd w)) → (Tw' w).card = (Tw w).card + 1) := by
  have hTw : Tw w = insert (hd w) ((Tw w).erase (hd w)) ∨ hd w ∉ Tw w := by
    by_cases h : hd w ∈ Tw w
    · left; exact (Finset.insert_erase h).symm
    · right; exact h
  have key : (Tw' w).erase (hd w) = (Tw w).erase (hd w) := by
    ext k; simp only [Tw, Tw', Finset.mem_erase, Finset.mem_filter]
    constructor <;> rintro ⟨hk, hv, ho⟩ <;> exact ⟨hk, hv, by simpa [hk] using ho⟩
  constructor
  · intro ho
    have h1 : hd w ∈ Tw w := Finset.mem_filter.2 ⟨hd_mem w, ho⟩
    have h2 : hd w ∉ Tw' w := by
      simp only [Tw', Finset.mem_filter, ite_true, Nat.odd_add_one, not_and, not_not]
      exact fun _ => ho
    rw [← Finset.card_erase_add_one h1, ← key, Finset.erase_eq_of_notMem h2]
  · intro ho
    have h1 : hd w ∉ Tw w := fun h => ho (Finset.mem_filter.1 h).2
    have h2 : hd w ∈ Tw' w := by
      simp only [Tw', Finset.mem_filter, ite_true, Nat.odd_add_one]
      exact ⟨hd_mem w, ho⟩
    rw [← Finset.card_erase_add_one h2, key, Finset.erase_eq_of_notMem h1]

/-- `q(w) = (n − |T'_w|)/2` -/
lemma qq_card (w : Tr) (hw : ML w) : 2 * qq w + (Tw' w).card = (vars w).card := by
  have e := pp_card w hw
  obtain ⟨c1, c2⟩ := Tw'_card w
  unfold qq
  by_cases h : Odd (mm w (hd w))
  · rw [if_pos h]; have := c1 h; omega
  · rw [if_neg h]; have := c2 h; omega

lemma Tw_sub (w : Tr) : Tw w ⊆ vars w := Finset.filter_subset _ _
lemma Tw'_sub (w : Tr) : Tw' w ⊆ vars w := Finset.filter_subset _ _

/-- `σ(w) = T \ {h(w)}` iff `T ∈ {T_w, T'_w}` (for `T ⊆ vars w`) -/
lemma sig_iff (w : Tr) {T : Finset ℕ} (hT : T ⊆ vars w) :
    sig w = T.erase (hd w) ↔ (T = Tw w ∨ T = Tw' w) := by
  have hs : sig w = (Tw w).erase (hd w) := by
    ext k; simp only [sig, Tw, Finset.mem_erase, Finset.mem_filter]; tauto
  have hs' : sig w = (Tw' w).erase (hd w) := by
    ext k; simp only [sig, Tw', Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hk, ho⟩; exact ⟨hk, hv, by simpa [hk] using ho⟩
    · rintro ⟨hk, hv, ho⟩; exact ⟨hv, hk, by simpa [hk] using ho⟩
  -- `T_w` and `T'_w` differ exactly in `h(w)`
  have hdiff : (hd w ∈ Tw w ↔ hd w ∉ Tw' w) := by
    simp [Tw, Tw', hd_mem, Nat.odd_add_one]
  constructor
  · intro h
    by_cases hh : hd w ∈ T
    · by_cases h1 : hd w ∈ Tw w
      · left; rw [← Finset.insert_erase hh, ← Finset.insert_erase h1, ← h, hs]
      · right
        have h2 : hd w ∈ Tw' w := by by_contra h2; exact h1 (hdiff.2 h2)
        rw [← Finset.insert_erase hh, ← Finset.insert_erase h2, ← h, hs']
    · by_cases h1 : hd w ∈ Tw w
      · right
        have h2 : hd w ∉ Tw' w := hdiff.1 h1
        rw [← Finset.erase_eq_of_notMem hh, ← Finset.erase_eq_of_notMem h2, ← h, hs']
      · left; rw [← Finset.erase_eq_of_notMem hh, ← Finset.erase_eq_of_notMem h1, ← h, hs]
  · rintro (rfl | rfl)
    · exact hs
    · exact hs'

end Tr

end DNov
