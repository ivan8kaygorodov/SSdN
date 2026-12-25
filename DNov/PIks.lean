import DNov.ThmG

/-!
# §7: Proposition `prop:ks` (B) — a monomial with prescribed `h(w)` and `σ(w)`

`w = (⋯((x_h (x_{s₁}(x_{s₂}(⋯(x_{s_p} x_{t₁})⋯)))) x_{t₂})⋯) x_{t_q}` has `h(w) = h` and
`σ(w) = {s₁,…,s_p}` (this part of [ks26, Lemma 4] is proved here).
-/

set_option linter.unusedSectionVars false

namespace DNov

namespace Tr

open Classical

/-- right-normed `y₁(y₂(⋯(y_p z)⋯))` -/
def rn : List ℕ → ℕ → Tr
  | [], z => leaf z
  | s :: ss, z => node (leaf s) (rn ss z)

/-- left-normed extension `(⋯(u t₁)⋯) t_q` -/
def ln : Tr → List ℕ → Tr
  | u, [] => u
  | u, t :: ts => ln (node u (leaf t)) ts

lemma vars_rn : ∀ (ss : List ℕ) (z : ℕ), vars (rn ss z) = insert z ss.toFinset
  | [], z => by simp [rn, vars]
  | s :: ss, z => by
    simp only [rn, vars, vars_rn ss z, List.toFinset_cons]
    ext k; simp <;> tauto

lemma hd_ln : ∀ (u : Tr) (ts : List ℕ), hd (ln u ts) = hd u
  | u, [] => rfl
  | u, t :: ts => by rw [ln, hd_ln]; rfl

lemma vars_ln : ∀ (u : Tr) (ts : List ℕ), vars (ln u ts) = vars u ∪ ts.toFinset
  | u, [] => by simp [ln]
  | u, t :: ts => by
    rw [ln, vars_ln, vars, vars]; ext k; simp <;> tauto

lemma ML_rn : ∀ (ss : List ℕ) (z : ℕ), (z :: ss).Nodup → ML (rn ss z)
  | [], z, _ => trivial
  | s :: ss, z, h => by
    refine ⟨trivial, ML_rn ss z ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢; exact ⟨h.1.2, h.2.2⟩
    · rw [vars_rn, vars]; simp only [Finset.disjoint_singleton_left, Finset.mem_insert,
        List.mem_toFinset, not_or]
      simp only [List.nodup_cons, List.mem_cons, not_or] at h
      exact ⟨fun e => h.1.1 e.symm, h.2.1⟩

lemma mm_rn : ∀ (ss : List ℕ) (z : ℕ), (z :: ss).Nodup → ∀ k,
    mm (rn ss z) k = if k ∈ ss then 1 else 0
  | [], z, _, k => by simp [rn, mm]
  | s :: ss, z, h, k => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    have ih := mm_rn ss z (List.nodup_cons.2 ⟨h.1.2, h.2.2⟩) k
    simp only [rn, mm, ih, hd, zero_add, List.mem_cons]
    by_cases hk : k = s
    · subst hk; simp [h.2.1]
    · simp [hk]

lemma ML_ln : ∀ (u : Tr) (ts : List ℕ), ML u → ts.Nodup → Disjoint (vars u) ts.toFinset →
    ML (ln u ts)
  | u, [], hu, _, _ => hu
  | u, t :: ts, hu, hn, hd' => by
    rw [ln]
    simp only [List.nodup_cons] at hn
    simp only [List.toFinset_cons, Finset.disjoint_insert_right] at hd'
    refine ML_ln _ ts ⟨hu, trivial, by simpa [vars] using hd'.1⟩ hn.2 ?_
    rw [vars, vars, Finset.disjoint_union_left]
    exact ⟨hd'.2, by simpa using hn.1⟩

lemma mm_ln : ∀ (u : Tr) (ts : List ℕ), Disjoint (vars u) ts.toFinset → ts.Nodup → ∀ k,
    mm (ln u ts) k = mm u k + (if k = hd u then ts.length else 0) + (if k ∈ ts then 0 else 0)
  | u, [], _, _, k => by simp [ln]
  | u, t :: ts, hd', hn, k => by
    simp only [List.nodup_cons] at hn
    simp only [List.toFinset_cons, Finset.disjoint_insert_right] at hd'
    rw [ln, mm_ln _ ts (by rw [vars, vars, Finset.disjoint_union_left]; exact ⟨hd'.2, by simpa using hn.1⟩)
      hn.2 k]
    simp only [mm, show hd (node u (leaf t)) = hd u from rfl, List.length_cons, add_zero, ite_self]
    split_ifs <;> omega

/-- the monomial of `prop:ks` (B) -/
def ksMon (h : ℕ) (ss : List ℕ) (t1 : ℕ) (ts : List ℕ) : Tr := ln (node (leaf h) (rn ss t1)) ts

variable {h t1 : ℕ} {ss ts : List ℕ} (hnd : (h :: t1 :: ss ++ ts).Nodup)
include hnd

lemma ksMon_nodup_parts : (t1 :: ss).Nodup ∧ ts.Nodup ∧ h ∉ t1 :: ss ∧ h ∉ ts ∧
    Disjoint (t1 :: ss).toFinset ts.toFinset := by
  have := hnd
  simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
    List.nodup_append] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · aesop
  · aesop
  · aesop
  · aesop
  · rw [List.disjoint_toFinset_iff_disjoint]; intro a ha hb; aesop

lemma ksMon_ML : ML (ksMon h ss t1 ts) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ksMon_nodup_parts hnd
  refine ML_ln _ _ ⟨trivial, ML_rn ss t1 h1, ?_⟩ h2 ?_
  · rw [vars, vars_rn]; simpa [List.mem_cons] using h3
  · rw [vars, vars, vars_rn, Finset.disjoint_union_left]
    refine ⟨by simpa using h4, ?_⟩
    simpa [List.toFinset_cons] using h5

lemma ksMon_hd : hd (ksMon h ss t1 ts) = h := by rw [ksMon, hd_ln]; rfl

lemma ksMon_vars : vars (ksMon h ss t1 ts) = (h :: t1 :: ss ++ ts).toFinset := by
  rw [ksMon, vars_ln, vars, vars, vars_rn]; ext k; simp <;> tauto

lemma ksMon_mm (k : ℕ) (hk : k ≠ h) : mm (ksMon h ss t1 ts) k = if k ∈ ss then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ksMon_nodup_parts hnd
  rw [ksMon, mm_ln _ _ (by
      rw [vars, vars, vars_rn, Finset.disjoint_union_left]
      exact ⟨by simpa using h4, by simpa [List.toFinset_cons] using h5⟩) h2,
    show hd (node (leaf h) (rn ss t1)) = h from rfl, if_neg hk, ite_self, add_zero, add_zero]
  simp only [mm, hd, zero_add, mm_rn ss t1 h1 k]
  simp [hk]

/-- **`prop:ks` (B)**: `h(w) = h`, `σ(w) = {s₁,…,s_p}` -/
theorem ksMon_sig : sig (ksMon h ss t1 ts) = ss.toFinset := by
  ext k
  simp only [sig, Finset.mem_filter, ksMon_hd hnd, ksMon_vars hnd, List.mem_toFinset]
  constructor
  · rintro ⟨-, hk, ho⟩
    rw [ksMon_mm hnd k hk] at ho
    by_contra hns; rw [if_neg hns] at ho; exact (Nat.not_odd_zero ho)
  · intro hs
    have hk : k ≠ h := by
      rintro rfl; obtain ⟨-, -, h3, -⟩ := ksMon_nodup_parts hnd; exact h3 (List.mem_cons_of_mem _ hs)
    refine ⟨by simp [hs], hk, ?_⟩
    rw [ksMon_mm hnd k hk, if_pos hs]; exact odd_one

end Tr

end DNov
