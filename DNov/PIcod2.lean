import DNov.PIcod

/-!
# §7: `C(P_n) = 𝒱_n`
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical

universe u

variable {K : Type u} [Field K] {n : ℕ}

lemma map_le_Vn (hn : 2 ≤ n) : Submodule.map (Cmap (K := K) n) (Pn n) ≤ Vn n := by
  rintro _ ⟨f, hf, rfl⟩
  rw [← Finsupp.sum_single f, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  rw [show Finsupp.single w (f w) = f w • Finsupp.single w 1 by simp, map_smul]
  exact Submodule.smul_mem _ _ (Cmap_single_mem hn (hf w hw).1 (hf w hw).2)

/-- the monomial attached to `S` (`h = min S`, `t₁ = min ([n] \ S)`) -/
noncomputable def wS (S : Finset ℕ) (h1 : S.Nonempty) (h2 : (Finset.range n \ S).Nonempty) : Tr :=
  ksMon (S.min' h1) ((S.erase (S.min' h1)).sort (· ≤ ·)) ((Finset.range n \ S).min' h2)
    (((Finset.range n \ S).erase ((Finset.range n \ S).min' h2)).sort (· ≤ ·))

lemma wS_nodup {S : Finset ℕ} (hS : S ⊆ Finset.range n) (h1 : S.Nonempty)
    (h2 : (Finset.range n \ S).Nonempty) :
    (S.min' h1 :: (Finset.range n \ S).min' h2 :: (S.erase (S.min' h1)).sort (· ≤ ·) ++
      ((Finset.range n \ S).erase ((Finset.range n \ S).min' h2)).sort (· ≤ ·)).Nodup := by
  have hm1 := S.min'_mem h1
  have hm2 := (Finset.range n \ S).min'_mem h2
  rw [Finset.mem_sdiff] at hm2
  simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, Finset.mem_sort,
    Finset.mem_erase, Finset.mem_sdiff, List.nodup_append, Finset.sort_nodup, true_and]
  refine ⟨?_, ?_, ?_⟩
  · aesop
  · aesop
  · intro a ha b hb hab; aesop

lemma wS_vars {S : Finset ℕ} (hS : S ⊆ Finset.range n) (h1 : S.Nonempty)
    (h2 : (Finset.range n \ S).Nonempty) : vars (wS (n := n) S h1 h2) = Finset.range n := by
  rw [wS, ksMon_vars (wS_nodup hS h1 h2)]
  have hm1 := S.min'_mem h1
  have hm2 := (Finset.range n \ S).min'_mem h2
  ext k
  simp only [List.toFinset_cons, List.toFinset_append, Finset.mem_insert, Finset.mem_union,
    List.mem_toFinset, Finset.mem_sort, Finset.mem_erase, Finset.mem_sdiff]
  have h3 := (Finset.mem_sdiff.1 hm2).1
  have h4 : ∀ x ∈ S, x < n := fun x hx => Finset.mem_range.1 (hS hx)
  have h5 := h4 _ hm1
  constructor
  · intro h; aesop
  · intro hk
    by_cases h : k ∈ S <;> by_cases e1 : k = S.min' h1 <;>
      by_cases e2 : k = (Finset.range n \ S).min' h2 <;> aesop

lemma wS_sig {S : Finset ℕ} (hS : S ⊆ Finset.range n) (h1 : S.Nonempty)
    (h2 : (Finset.range n \ S).Nonempty) :
    sig (wS (n := n) S h1 h2) = S.erase (S.min' h1) ∧ hd (wS (n := n) S h1 h2) = S.min' h1 := by
  refine ⟨?_, ksMon_hd (wS_nodup hS h1 h2)⟩
  rw [wS, ksMon_sig (wS_nodup hS h1 h2), Finset.sort_toFinset]

/-- the elementary vector `ε_{S∖h} + ε_S` lies in the image -/
lemma eS_mem {S : Finset ℕ} (hS : S ⊆ Finset.range n) (h1 : S.Nonempty)
    (h2 : (Finset.range n \ S).Nonempty) :
    Cmap (K := K) n (Finsupp.single (wS S h1 h2) 1) ∈ Submodule.map (Cmap (K := K) n) (Pn n) :=
  ⟨_, fun w hw => by
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
    subst hw
    exact ⟨ksMon_ML (wS_nodup hS h1 h2), wS_vars hS h1 h2⟩, rfl⟩

lemma eS_apply {S : Finset ℕ} (hS : S ⊆ Finset.range n) (h1 : S.Nonempty)
    (h2 : (Finset.range n \ S).Nonempty) (T : Sub n) :
    Cmap (K := K) n (Finsupp.single (wS S h1 h2) 1) T =
      if T.1 = S ∨ T.1 = S.erase (S.min' h1) then 1 else 0 := by
  rw [Cmap_single n _ (wS_vars hS h1 h2), (wS_sig hS h1 h2).1, (wS_sig hS h1 h2).2]
  congr 1
  apply propext
  have hm := S.min'_mem h1
  constructor
  · intro h
    by_cases hT : S.min' h1 ∈ T.1
    · left; rw [← Finset.insert_erase hT, ← h, Finset.insert_erase hm]
    · right; rw [h, Finset.erase_eq_of_notMem hT]
  · rintro (h | h)
    · rw [h]
    · rw [h]; simp

end DNov
