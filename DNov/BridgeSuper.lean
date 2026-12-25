import DNov.BridgeApps
import S2.SuperB

/-!
# Theorem `thm:G` (A), superalgebra part

`𝐍(𝓕, d) ⊗ G` (`𝓕` a field, `d ≠ 0`) generates the variety of anti-Novikov superalgebras: a
multilinear polynomial is a graded identity of `𝐍(𝓕,d) ⊗ G` iff it is a graded identity of every
anti-Novikov superalgebra. The super-side results come from `S2Lean` (`twistA`: Lemma `lem:twist`,
`superA_gen`: `S₂ ⊗ G` generates the anti-Novikov superalgebras); the step
`Id(𝐍(𝓕,d)) = Id(𝐒₂)` is `prop_piNF_B`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr

/-- evaluation in `S2Paper.BilAlg L` agrees with our evaluation for `L` -/
lemma bil_lift {M : Type*} [AddCommGroup M] [Module ℂ M] (L : Mult ℂ M) (a : ℕ → S2Paper.BilAlg L) :
    ∀ w : Tr, S2Paper.BilAlg.toM L (FreeMagma.lift a (toFM w)) = eval L (fun k => S2Paper.BilAlg.toM L (a k)) w
  | leaf k => by
    show S2Paper.BilAlg.toM L (FreeMagma.lift a (FreeMagma.of k)) = _
    simp [Tr.eval]
  | node u v => by
    show S2Paper.BilAlg.toM L (FreeMagma.lift a (toFM u * toFM v)) = _
    rw [map_mul, S2Paper.BilAlg.toM_mul, bil_lift L a u, bil_lift L a v, Tr.eval]

lemma bil_ev {M : Type*} [AddCommGroup M] [Module ℂ M] (L : Mult ℂ M) (a : ℕ → S2Paper.BilAlg L)
    (f : Tr →₀ ℂ) :
    S2Paper.BilAlg.toM L (S2Paper.ev a (psiB f)) = evalP L (fun k => S2Paper.BilAlg.toM L (a k)) f := by
  rw [evalP_lc]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h1 h2 => simp only [map_add, h1, h2]
  | single w c =>
    rw [psiB_single, map_smul, S2Paper.ev_mon, map_smul, bil_lift, Finsupp.linearCombination_single]

/-- identities of `S2Paper.BilAlg L` are the identities of `L` -/
lemma bil_ident {M : Type*} [AddCommGroup M] [Module ℂ M] (L : Mult ℂ M) (f : Tr →₀ ℂ) :
    S2Paper.IsIdentity (S2Paper.BilAlg L) (psiB f) ↔ IsIdent L f := by
  constructor
  · intro h X
    have := h fun k => S2Paper.BilAlg.of L (X k)
    have e := congrArg (S2Paper.BilAlg.toM L) this
    rw [bil_ev, map_zero] at e
    simpa using e
  · intro h a
    apply (S2Paper.BilAlg.toM L).injective
    rw [bil_ev, h, map_zero]

/-- multilinearity in the two models -/
lemma ML_toFM : ∀ w : Tr, (S2Paper.vars (toFM w)).Nodup → ML w ∧
    (S2Paper.vars (toFM w)).toFinset = vars w
  | leaf k, _ => by simp [toFM, S2Paper.vars, vars, ML]
  | node u v, h => by
    have h' : (S2Paper.vars (toFM u) + S2Paper.vars (toFM v)).Nodup := h
    rw [Multiset.nodup_add] at h'
    obtain ⟨hu, hvars⟩ := ML_toFM u h'.1
    obtain ⟨hv, hvars'⟩ := ML_toFM v h'.2.1
    refine ⟨⟨hu, hv, ?_⟩, ?_⟩
    · rw [← hvars, ← hvars', Finset.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      exact Multiset.disjoint_left.1 h'.2.2 (Multiset.mem_toFinset.1 ha) (Multiset.mem_toFinset.1 hb)
    · show (S2Paper.vars (toFM u) + S2Paper.vars (toFM v)).toFinset = vars u ∪ vars v
      rw [Multiset.toFinset_add, hvars, hvars']

lemma isML_of_MLOn {n : ℕ} {g : S2Paper.FA} (hg : S2Paper.IsMLOn (Multiset.range n) g) :
    IsML n (psiB.symm g) := by
  intro w hw
  have hmem : toFM w ∈ g.coeff.support := by
    have : (psiB.symm g) w = g.coeff (toFM w) := by
      simp [psiB, eTr, Finsupp.domLCongr_apply]
    rw [Finsupp.mem_support_iff] at hw ⊢; rwa [← this]
  have hv := hg.2 _ hmem
  obtain ⟨h1, h2⟩ := ML_toFM w (hv ▸ Multiset.nodup_range n)
  refine ⟨h1, ?_⟩
  rw [← h2, hv]; ext k; simp

lemma s2L_eq : S2Paper.s2L = NF (K := ℂ) ℂ 1 := by
  ext x y <;> simp

/-- **Theorem `thm:G` (A)**, superalgebra part: `𝐍(𝓕,d) ⊗ G` generates the variety of anti-Novikov
superalgebras (multilinear graded identities) -/
theorem thm_G_super_A {F : Type*} [Field F] [Algebra ℂ F] {d : F} (hd : d ≠ 0) (par : ℕ → Bool)
    {n : ℕ} {f : S2Paper.FA} (hf : S2Paper.IsMLOn (Multiset.range n) f) :
    S2Paper.IsGrId (S2Paper.tensG (S2Paper.BilAlg (NF (K := ℂ) F d))) par f ↔
    ∀ (A : Type) [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
      [SMulCommClass ℂ A A] (Γ : S2Paper.Z2Grad A), S2Paper.IsVSuper {S2Paper.anovP, S2Paper.rcP} Γ →
      S2Paper.IsGrId Γ par f := by
  rw [← S2Paper.superA_gen par hf, S2Paper.twistA hf, S2Paper.twistA hf]
  set g := S2Paper.starP par f
  have hg : IsML n (psiB.symm g) := isML_of_MLOn (hf.star par)
  have e1 := bil_ident (NF (K := ℂ) F d) (psiB.symm g)
  have e2 := bil_ident S2Paper.s2L (psiB.symm g)
  rw [LinearEquiv.apply_symm_apply] at e1 e2
  rw [e1]
  change _ ↔ S2Paper.IsIdentity (S2Paper.BilAlg S2Paper.s2L) g
  rw [e2, s2L_eq, prop_piNF_B (fun e => pow_ne_zero e hd) hg, ident_iso S2iso]

end DNov

namespace DNov

open Tr

/-- evaluation in an algebra of `S2Lean` agrees with our evaluation for its multiplication -/
lemma ring_lift {B : Type} [NonUnitalNonAssocRing B] [Module ℂ B] [IsScalarTower ℂ B B]
    [SMulCommClass ℂ B B] (a : ℕ → B) : ∀ w : Tr,
    FreeMagma.lift a (toFM w) = eval (LinearMap.mul ℂ B) a w
  | leaf k => by show FreeMagma.lift a (FreeMagma.of k) = _; simp [Tr.eval]
  | node u v => by
    show FreeMagma.lift a (toFM u * toFM v) = _
    rw [map_mul, ring_lift a u, ring_lift a v, Tr.eval, LinearMap.mul_apply']

lemma ring_ident {B : Type} [NonUnitalNonAssocRing B] [Module ℂ B] [IsScalarTower ℂ B B]
    [SMulCommClass ℂ B B] (f : Tr →₀ ℂ) :
    S2Paper.IsIdentity B (psiB f) ↔ IsIdent (LinearMap.mul ℂ B) f := by
  have key : ∀ a : ℕ → B, S2Paper.ev a (psiB f) = evalP (LinearMap.mul ℂ B) a f := by
    intro a
    rw [evalP_lc]
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' h1 h2 => simp only [map_add, h1, h2]
    | single w c => rw [psiB_single, map_smul, S2Paper.ev_mon, ring_lift,
        Finsupp.linearCombination_single]
  exact ⟨fun h X => (key X) ▸ h X, fun h a => (key a).symm ▸ h a⟩

/-- the bicommutative identities `x(yz) − y(xz)` and `(xy)z − (xz)y` in `S2Paper.FA` -/
noncomputable def lcP' : S2Paper.FA :=
  S2Paper.X 0 * (S2Paper.X 1 * S2Paper.X 2) - S2Paper.X 1 * (S2Paper.X 0 * S2Paper.X 2)
noncomputable def bicomS : Set S2Paper.FA := {lcP', S2Paper.rcP}

lemma lcP'_mem : lcP' ∈ S2Paper.Pmult 3 := by
  have : lcP' = S2Paper.mon (FreeMagma.of 0 * (FreeMagma.of 1 * FreeMagma.of 2)) -
      S2Paper.mon (FreeMagma.of 1 * (FreeMagma.of 0 * FreeMagma.of 2)) := by
    simp [lcP', S2Paper.mon_of]
  rw [this]
  refine sub_mem ?_ ?_ <;>
    exact Submodule.subset_span ⟨_, (show S2Paper.vars _ = Multiset.range 3 by decide), rfl⟩

lemma bicomS_ML : S2Paper.MultilinSet bicomS := by
  rintro g (rfl | rfl)
  · exact ⟨_, S2Paper.isMLOn_of_mem lcP'_mem⟩
  · exact ⟨_, S2Paper.isMLOn_of_mem S2Paper.rcP_mem⟩

/-- the three-variable assignment `x₀ ↦ x`, `x₁ ↦ y`, `x₂ ↦ z` -/
def asg3 {B : Type*} (x y z : B) (k : ℕ) : B := if k = 0 then x else if k = 1 then y else z

/-- **Theorem `thm:G` (B)**, superalgebra part: `𝐖_r(𝐕) ⊗ G` (`𝐕 ≠ 0`) generates the variety of
bicommutative superalgebras (multilinear graded identities; [dit11] as the hypothesis `DIT`) -/
theorem thm_G_super_B (dit : DIT ℂ) {r : ℕ} {Vs : Submodule ℂ (Fin r → ℂ)} (hV : Vs ≠ ⊥)
    (par : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) {f : S2Paper.FA}
    (hf : S2Paper.IsMLOn (Multiset.range n) f) :
    S2Paper.IsGrId (S2Paper.tensG (S2Paper.BilAlg (WAlg r Vs))) par f ↔
    ∀ (A : Type) [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
      [SMulCommClass ℂ A A] (Γ : S2Paper.Z2Grad A), S2Paper.IsVSuper bicomS Γ →
      S2Paper.IsGrId Γ par f := by
  rw [S2Paper.twistB bicomS_ML par hf, S2Paper.twistA hf]
  set g := S2Paper.starP par f
  have hg : IsML n (psiB.symm g) := isML_of_MLOn (hf.star par)
  have hgg : g = psiB (psiB.symm g) := by simp
  rw [hgg, bil_ident, prop_piW_variety dit hV hg hn]
  constructor
  · intro h B _ _ _ _ hB
    rw [ring_ident]
    refine h B (LinearMap.mul ℂ B) ⟨fun x y z => ?_, fun x y z => ?_⟩
    · have := hB lcP' (by simp [bicomS]) (asg3 x y z)
      simp [lcP', asg3, sub_eq_zero] at this
      simp [this]
    · have := hB S2Paper.rcP (by simp [bicomS]) (asg3 x y z)
      simp [S2Paper.rcP, asg3, sub_eq_zero] at this
      simpa using this
  · intro H V _ _ μ hμ
    rw [← bil_ident]
    refine H (S2Paper.BilAlg μ) fun g' hg' a => ?_
    rcases hg' with rfl | rfl
    · apply (S2Paper.BilAlg.toM μ).injective
      have := hμ.1 (S2Paper.BilAlg.toM μ (a 0)) (S2Paper.BilAlg.toM μ (a 1)) (S2Paper.BilAlg.toM μ (a 2))
      simp only [zero_smul, zero_sub, neg_inj] at this
      simp [lcP', map_sub, this]
    · apply (S2Paper.BilAlg.toM μ).injective
      have := hμ.2 (S2Paper.BilAlg.toM μ (a 0)) (S2Paper.BilAlg.toM μ (a 1)) (S2Paper.BilAlg.toM μ (a 2))
      simp [S2Paper.rcP, map_sub, this]

end DNov
