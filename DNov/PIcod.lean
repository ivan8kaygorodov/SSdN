import DNov.PIks

/-!
# §7: the image of `f ↦ (C_T(f))_T`

For multilinear polynomials of degree `n ≥ 2`, the vectors `(C_T(f))_{T ⊆ [n]}` fill exactly
`𝒱_n = {φ : φ([n]) = 0, ∑_T (−1)^{|T|} φ(T) = 0}` (the combinatorial core of [ks26, Theorem 9];
the existence of monomials is `prop:ks` (B), proved in `PIks`).
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical

universe u

variable {K : Type u} [Field K] (n : ℕ)

/-- multilinear polynomials of degree `n` in `x_0,…,x_{n−1}` -/
noncomputable def Pn : Submodule K (Tr →₀ K) where
  carrier := {f | IsML n f}
  add_mem' {f g} hf hg w hw := by
    rcases Finset.mem_union.1 (Finsupp.support_add hw) with h | h
    · exact hf w h
    · exact hg w h
  zero_mem' w hw := by simp at hw
  smul_mem' c f hf w hw := hf w (Finsupp.support_smul hw)

/-- subsets of `[n] = {0,…,n−1}` -/
abbrev Sub := {T : Finset ℕ // T ∈ (Finset.range n).powerset}

/-- `f ↦ (C_T(f))_T` -/
noncomputable def Cmap : (Tr →₀ K) →ₗ[K] (Sub n → K) :=
  LinearMap.pi fun T => Finsupp.linearCombination K
    (fun w => if sig w = T.1.erase (hd w) then (1 : K) else 0)

lemma Cmap_apply (f : Tr →₀ K) (T : Sub n) : Cmap (K := K) n f T = CT f T.1 := by
  simp [Cmap, CT, Finsupp.linearCombination_apply, Finsupp.sum]

/-- `𝒱_n` -/
noncomputable def Vn : Submodule K (Sub n → K) where
  carrier := {φ | φ ⟨Finset.range n, Finset.mem_powerset_self _⟩ = 0 ∧
    ∑ T, (-1 : K) ^ T.1.card * φ T = 0}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨rfl, by simp⟩
  smul_mem' c a ha := ⟨by simp [ha.1], by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha.2, mul_zero]⟩

/-- the indicator of the pair `{σ, σ ∪ {h}}` -/
lemma Cmap_single (w : Tr) (hv : vars w = Finset.range n) (T : Sub n) :
    Cmap (K := K) n (Finsupp.single w 1) T = if sig w = T.1.erase (hd w) then 1 else 0 := by
  simp [Cmap]

variable {n}

lemma Cmap_single_mem (hn : 2 ≤ n) {w : Tr} (hw : ML w) (hv : vars w = Finset.range n) :
    Cmap (K := K) n (Finsupp.single w 1) ∈ Vn (K := K) n := by
  have hsub : ∀ T : Sub n, T.1 ⊆ vars w := fun T => by rw [hv]; exact Finset.mem_powerset.1 T.2
  change _ ∧ _
  refine ⟨?_, ?_⟩
  · rw [Cmap_single n w hv, if_neg]
    intro hs
    rcases (sig_iff w (by rw [hv])).1 hs with h | h
    · have := pp_card w hw; rw [hv, Finset.card_range, ← h] at this; simp at this; omega
    · -- `|T'_w| = n` would force `q(w) = 0`
      have := qq_card w hw
      rw [hv, Finset.card_range, ← h, Finset.card_range] at this
      have hq : qq w = 0 := by omega
      -- but `m_{h(w)}(w) ≥ 1` for `deg w ≥ 2`
      cases w with
      | leaf k => simp [vars] at hv; have := congrArg Finset.card hv; simp at this; omega
      | node a b =>
        have h1 : 1 ≤ Tr.mm (node a b) (hd (node a b)) := mm_hd_node a b
        have hpp : pp (node a b) ≥ Tr.mm (node a b) (hd (node a b)) / 2 :=
          Finset.single_le_sum (f := fun k => Tr.mm (node a b) k / 2) (fun _ _ => Nat.zero_le _)
            (hd_mem _)
        have hq1 : 1 ≤ qq (node a b) := by
          unfold qq
          by_cases ho : Odd (Tr.mm (node a b) (hd (node a b)))
          · rw [if_pos ho]; omega
          · rw [if_neg ho]; rw [Nat.not_odd_iff_even] at ho; obtain ⟨j, hj⟩ := ho; omega
        omega
  · -- the two subsets `T_w`, `T'_w` have opposite parity of cardinality
    have heq : ∀ T : Sub n, (if sig w = T.1.erase (hd w) then (1 : K) else 0) =
        (if T.1 = Tw w then 1 else 0) + (if T.1 = Tw' w then 1 else 0) := by
      intro T
      have hne : Tw w ≠ Tw' w := by
        intro h; have h1 := pp_card w hw; have h2 := qq_card w hw; rw [h] at h1; omega
      have hsi := sig_iff w (hsub T)
      by_cases hs : sig w = T.1.erase (hd w)
      · rw [if_pos hs]
        rcases hsi.1 hs with h | h
        · rw [if_pos h, if_neg (h ▸ hne)]; simp
        · rw [if_neg (fun h' => hne (h'.symm.trans h)), if_pos h]; simp
      · rw [if_neg hs, if_neg (fun h => hs (hsi.2 (Or.inl h))),
          if_neg (fun h => hs (hsi.2 (Or.inr h)))]; simp
    have hsum : ∀ A : Finset ℕ, A ⊆ Finset.range n →
        ∑ T : Sub n, (-1 : K) ^ T.1.card * (if T.1 = A then 1 else 0) = (-1 : K) ^ A.card := by
      intro A hA
      rw [Finset.sum_eq_single ⟨A, Finset.mem_powerset.2 hA⟩]
      · simp
      · intro T _ hT; rw [if_neg (fun h => hT (Subtype.ext h)), mul_zero]
      · simp
    simp only [Cmap_single n w hv, heq, mul_add, Finset.sum_add_distrib]
    rw [hsum _ (hv ▸ Tw_sub w), hsum _ (hv ▸ Tw'_sub w)]
    obtain ⟨c1, c2⟩ := Tw'_card w
    by_cases ho : Odd (Tr.mm w (hd w))
    · rw [← c1 ho, pow_succ]; ring
    · rw [c2 ho, pow_succ]; ring

end DNov
