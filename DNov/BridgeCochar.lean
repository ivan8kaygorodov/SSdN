import DNov.DitApps
import S2.Cochar

/-!
# `prop:ks` (E): the cocharacter of `𝔄𝔑` (from `S2Lean`)

`S2Lean` proves [ks26, Theorem 13]: `χ_n(𝔄𝔑) = ∑_{k<n} fix_k − 1` (`S2Paper.cochar_AN`) and, given
Young's rule `χ_{M_k} = ∑_{j ≤ min(k,n−k)} χ_{(n−j,j)}` (a cited classical result, the hypothesis
`hY`), `χ_n(𝔄𝔑) = (n−1)χ_{(n)} + ∑_{j=1}^{⌊n/2⌋}(n−2j+1)χ_{(n−j,j)}` (`S2Paper.cochar_young`).
There `𝔄𝔑` is given by the T-ideal `S2Paper.TAN`; `map_cons_eq_TAN` shows that it is the image of
our T-ideal `Cons {anovP, rcP}` under the identification `psiB`, so the two models describe the same
variety.
-/

set_option linter.unusedSectionVars false

namespace DNov

/-- the consequences of (eq:anov), (eq:rc) in our model map into `S2Paper.TAN` -/
lemma cons_le_TAN : ∀ {g : Tr →₀ ℂ}, Cons {anovP, rcP} g → psiB g ∈ S2Paper.TAN := by
  have hT := S2Paper.Tgen_isTIdeal {S2Paper.anovP, S2Paper.rcP}
  intro g hg
  induction hg with
  | gen hs =>
    rcases hs with rfl | rfl
    · rw [psiB_anovP]; exact neg_mem (S2Paper.subset_Tgen _ (by simp))
    · rw [psiB_rcP]; exact S2Paper.subset_Tgen _ (by simp)
  | zero => simp
  | add _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
  | mulL g _ h1 => rw [psiB_mulP]; exact (hT.1 _ (psiB g) h1).2
  | mulR g _ h1 => rw [psiB_mulP]; exact (hT.1 _ (psiB g) h1).1
  | subst σ _ h1 => rw [psiB_subst]; exact hT.2 _ _ h1

/-- `psiB` maps the T-ideal `Cons {anovP, rcP}` onto `S2Paper.TAN` -/
theorem map_cons_eq_TAN :
    Submodule.map psiB.toLinearMap (consSub {anovP (K := ℂ), rcP}) = S2Paper.TAN := by
  refine le_antisymm ?_ TAN_le_map
  rintro _ ⟨g, hg, rfl⟩
  exact cons_le_TAN hg

/-- **`prop:ks` (E)**, the cocharacter ([ks26, Theorem 13], from `S2Lean`): for `n ≥ 2`,
`χ_n(𝔄𝔑)(σ) = ∑_{k=0}^{n-1} fix_k(σ) − 1`, i.e. `𝒫_n ≅ (⊕_{k<n} M_k) ⊖ S^{(n)}` -/
theorem prop_ks_E_cochar {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    S2Paper.cochar S2Paper.TAN (S2Paper.Tgen_isTIdeal _) n σ =
      ∑ k ∈ Finset.range n, (S2Paper.fixK n k σ : ℂ) - 1 :=
  S2Paper.cochar_AN hn σ

/-- **`prop:ks` (E)**, the decomposition into irreducibles, given Young's rule `hY` (cited):
`χ_n(𝔄𝔑) = (n−1)χ_{(n)} + ∑_{j=1}^{⌊n/2⌋}(n−2j+1)χ_{(n−j,j)}` -/
theorem prop_ks_E_young {n : ℕ} (hn : 2 ≤ n) (χ : ℕ → Equiv.Perm (Fin n) → ℂ)
    (hY : ∀ k ≤ n, ∀ σ, (S2Paper.fixK n k σ : ℂ) = ∑ j ∈ Finset.range (min k (n - k) + 1), χ j σ)
    (σ : Equiv.Perm (Fin n)) :
    S2Paper.cochar S2Paper.TAN (S2Paper.Tgen_isTIdeal _) n σ =
      (n - 1 : ℂ) * χ 0 σ + ∑ j ∈ Finset.Icc 1 (n / 2), ((n : ℂ) - 2 * j + 1) * χ j σ :=
  S2Paper.cochar_young hn χ hY σ

end DNov
