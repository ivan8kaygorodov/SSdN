import DNov.ThmA

/-!
# §3.2: bicommutative superalgebras — `lem:psi`, `prop:bicom`, `thm:C`
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `𝐍₀₆`: `(α,β)(γ,ε) = ((α+β)γ, 0)` -/
def N06 : Mult K (K × K) :=
  LinearMap.mk₂ K (fun x y => ((x.1 + x.2) * y.1, 0))
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)

@[simp] lemma N06_apply (x y : K × K) : N06 (K := K) x y = ((x.1 + x.2) * y.1, 0) := rfl

variable [IsAlgClosed K] [FiniteDimensional K V] [CharZero K] {μ : Mult K V} {G : Grading μ}

/-- the bicommutative super-identities -/
lemma bicom_left (h : IsDNovSuper (0 : K) G) {i j k : ZMod 2} {x y z : V} (hx : x ∈ G.part i)
    (hy : y ∈ G.part j) (hz : z ∈ G.part k) : μ x (μ y z) = sgn (K := K) i j • μ y (μ x z) := by
  have := h.1 i j k x y z hx hy hz
  simp only [zero_smul, zero_sub, smul_neg] at this
  exact neg_inj.1 this

/-- `lem:rnil` + `lem:sop` for a graded subalgebra: if `R_x` is nilpotent for every even `x ∈ 𝓙`,
then `𝓙` is right nilpotent -/
theorem rnil_graded_sub {δ : K} (h : IsDNovSuper δ G) {J : Submodule K V}
    (hcl : ∀ x ∈ J, ∀ y ∈ J, μ x y ∈ J) (hgr : J = J ⊓ G.part 0 ⊔ J ⊓ G.part 1)
    (hnil : ∀ x ∈ J, x ∈ G.part 0 → IsNilpotent (R μ x)) : IsRightNil (subMult μ J hcl) := by
  let I0 : Submodule K J := (G.part 0).comap J.subtype
  let I1 : Submodule K J := (G.part 1).comap J.subtype
  let b0 := Module.finBasis K I0
  let b1 := Module.finBasis K I1
  let bs : List J := (List.ofFn fun i => (b0 i : J)) ++ List.ofFn fun i => (b1 i : J)
  have hmem : ∀ a ∈ bs, ∃ i, (a : V) ∈ G.part i := by
    intro a ha
    simp only [bs, List.mem_append, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, (b0 i).2⟩
    · exact ⟨1, (b1 i).2⟩
  have hRcoe : ∀ (a : J) (k : ℕ) (w : J),
      ((((R (subMult μ J hcl) a) ^ k) w : J) : V) = ((R μ a) ^ k) w := by
    intro a k
    induction k with
    | zero => intro w; simp
    | succ k ih => intro w; rw [pow_succ', Module.End.mul_apply, R_apply, subMult_coe, ih,
        pow_succ', Module.End.mul_apply, R_apply]
  refine rightNil_of_list bs ?_ (fun a ha c hc => ?_) (fun a ha => ?_)
  · rw [eq_top_iff]
    intro v _
    have hv : (v : V) ∈ J ⊓ G.part 0 ⊔ J ⊓ G.part 1 := hgr ▸ v.2
    obtain ⟨v0, ⟨hv0I, h0⟩, v1, ⟨hv1I, h1⟩, hv⟩ := Submodule.mem_sup.1 hv
    have e : v = ⟨v0, hv0I⟩ + ⟨v1, hv1I⟩ := Subtype.ext (by simp [hv])
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · have : (⟨⟨v0, hv0I⟩, h0⟩ : I0) ∈ Submodule.span K (Set.range b0) := b0.span_eq ▸ Submodule.mem_top
      have := Submodule.apply_mem_span_image_of_mem_span I0.subtype this
      refine Submodule.span_mono ?_ (by simpa [← Set.range_comp] using this)
      rintro _ ⟨i, rfl⟩; simp [bs, List.mem_ofFn]
    · have : (⟨⟨v1, hv1I⟩, h1⟩ : I1) ∈ Submodule.span K (Set.range b1) := b1.span_eq ▸ Submodule.mem_top
      have := Submodule.apply_mem_span_image_of_mem_span I1.subtype this
      refine Submodule.span_mono ?_ (by simpa [← Set.range_comp] using this)
      rintro _ ⟨i, rfl⟩; simp [bs, List.mem_ofFn]
  · obtain ⟨i, hi⟩ := hmem a ha
    obtain ⟨j, hj⟩ := hmem c hc
    refine ⟨sgn (K := K) j i, LinearMap.ext fun w => Subtype.ext ?_⟩
    have := congrArg (fun f : End K V => f w) (lem_sop h hj hi)
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Submodule.coe_smul, R_apply, subMult_coe]
    simpa [R_apply] using this
  · obtain ⟨i, hi⟩ := hmem a ha
    rcases Grading.part_cases i with rfl | rfl
    · obtain ⟨k, hk⟩ := hnil a a.2 hi
      refine ⟨k, LinearMap.ext fun w => Subtype.ext ?_⟩
      rw [hRcoe, hk]; rfl
    · refine ⟨2, LinearMap.ext fun w => Subtype.ext ?_⟩
      rw [hRcoe, pow_two, odd_sq h hi]; rfl

/-- an even `x` on which all roots vanish has nilpotent `R_x` -/
lemma nil_of_roots_zero {δ : K} (h : IsDNovSuper δ G) {x : V} (hx : x ∈ G.part 0)
    (hr : ∀ κ ∈ sroots h, κ ⟨x, hx⟩ = 0) : IsNilpotent (R μ x) := by
  let k := ∑ κ ∈ sroots h, maxGenEigenspaceIndex (R μ x) (κ ⟨x, hx⟩)
  refine ⟨k, LinearMap.ext fun v => ?_⟩
  rw [sum_piS h v, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun κ hκ => ?_
  have hle : maxGenEigenspaceIndex (R μ x) (κ ⟨x, hx⟩) ≤ k := by
    classical
    exact Finset.single_le_sum (f := fun κ : Module.Dual K (G.part 0) =>
      maxGenEigenspaceIndex (R μ x) (κ ⟨x, hx⟩)) (fun _ _ => Nat.zero_le _) hκ
  have := pow_apply_eq_zero_of_le (pow_sub_index_eq_zero _ _
    ((Submodule.mem_iInf _).1 (piS_mem h κ v) ⟨x, hx⟩)) hle
  rwa [hr κ hκ, zero_smul, sub_zero] at this

section psi

variable (h : IsDNovSuper (0 : K) G) (l : Module.Dual K (G.part 0)) (hl : prsD μ (G.part 0) l ≠ ⊥)
  (z : G.part 0) (hz : l z = 1)

/-- `ψ(y) = λ(yz)` -/
noncomputable def psi (y : V) : K := lext G l (μ y z)

include h hz in
lemma lext_z : lext G l (z : V) = 1 := by rw [lext_even, hz]

lemma psi_odd {y : V} (hy : y ∈ G.part 1) : psi l z y = 0 := by
  have := G.mul_mem 1 0 _ _ hy z.2
  simp only [add_zero] at this
  exact lext_odd l this

include h hz in
/-- `lem:psi` (A): `y w = ψ(y) w` for every homogeneous common eigenvector `w ∈ 𝔄_λ` -/
theorem lem_psi_A {w : V} {iw : ZMod 2} (hiw : w ∈ G.part iw)
    (hwe : ∀ x, μ w x = lext G l x • w) (y : V) : μ y w = psi l z y • w := by
  revert y
  refine G.induction (fun j y hy => ?_) (fun a b ha hb => ?_)
  · have := bicom_left h hiw hy z.2
    rw [hwe (μ y z), hwe z, lext_z h l z hz, one_smul] at this
    rcases Grading.part_cases j with rfl | rfl
    · rw [sgn_zero_right, one_smul] at this; rw [psi, this]
    · rw [psi_odd l z hy, zero_smul]
      have h2 : lext G l (μ y z) = 0 := psi_odd l z hy
      rw [h2, zero_smul] at this
      have := congrArg (fun t => sgn (K := K) iw 1 • t) this
      simp only [smul_zero, smul_smul, sgn_sq, one_smul] at this
      exact this.symm
  · rw [map_add, LinearMap.add_apply, ha, hb, psi, psi, psi, map_add, LinearMap.add_apply, map_add,
      add_smul]

include h hl hz in
/-- `lem:psi` (B): `λ(xy) = ψ(x)λ(y)`, `ψ(xy) = ψ(x)λ(y)` -/
theorem lem_psi_B (x y : V) :
    lext G l (μ x y) = psi l z x * lext G l y ∧ psi l z (μ x y) = psi l z x * lext G l y := by
  obtain ⟨w, -, hw0, ⟨iw, hiw⟩, hwe⟩ := lem_snil_eigvec h l hl
  have hA := lem_psi_A h l z hz hiw hwe
  -- the homogeneous case
  have hom : ∀ j k x y, x ∈ G.part j → y ∈ G.part k →
      lext G l (μ x y) = psi l z x * lext G l y ∧ psi l z (μ x y) = psi l z x * lext G l y := by
    intro j k x y hx hy
    have hodd_or : sgn (K := K) iw j = 1 ∨ psi l z x = 0 := by
      rcases Grading.part_cases j with rfl | rfl
      · left; exact sgn_zero_right iw
      · right; exact psi_odd l z hx
    have hodd_or' : sgn (K := K) iw k = 1 ∨ lext G l y = 0 := by
      rcases Grading.part_cases k with rfl | rfl
      · left; exact sgn_zero_right iw
      · right; exact lext_odd l hy
    constructor
    · -- `w(xy) = ± x(wy)`
      have := bicom_left h hiw hx hy
      rw [hwe (μ x y), hwe y, map_smul, hA x, smul_smul, smul_smul] at this
      have h2 := (smul_left_injective K hw0) this
      try simp only at h2
      rcases hodd_or with e | e
      · rw [h2, e, one_mul, mul_comm]
      · rw [h2, e]; ring
    · -- `(xw)y = ±(xy)w`
      have := h.2 j iw k x w y hx hiw hy
      rw [hA x, map_smul, LinearMap.smul_apply, hwe y, smul_smul, hA (μ x y), smul_smul] at this
      have h2 := (smul_left_injective K hw0) this
      try simp only at h2
      rcases hodd_or' with e | e
      · rw [e, one_mul] at h2; rw [← h2]; try ring
      · rw [e, mul_zero] at h2; rw [e, mul_zero]
        rcases mul_eq_zero.1 h2.symm with h3 | h3
        · exact absurd h3 (by unfold sgn; split_ifs <;> norm_num)
        · exact h3
  have hpsi_add : ∀ u v, psi l z (u + v) = psi l z u + psi l z v := fun u v => by
    simp [psi, map_add]
  revert x
  refine G.induction (fun j x hx => ?_) (fun a b ha hb => ?_)
  · revert y
    refine G.induction (fun k y hy => hom j k x y hx hy) (fun a b ha hb => ?_)
    rw [map_add, map_add, hpsi_add, ha.1, hb.1, ha.2, hb.2, map_add, mul_add]
    exact ⟨rfl, rfl⟩
  · rw [map_add, LinearMap.add_apply, map_add, hpsi_add, hpsi_add, ha.1, hb.1, ha.2, hb.2, add_mul]
    exact ⟨rfl, rfl⟩

/-- `φ(x) = λ(x) e₁ + (ψ(x) − λ(x)) e₂` -/
noncomputable def phi : V →ₗ[K] K × K :=
  LinearMap.prod (lext G l) ((lext G l).comp (R μ z) - lext G l)

include h hl hz in
/-- `lem:psi` (C): `φ : 𝔄 → 𝐍₀₆` is a homomorphism vanishing on `𝔄₁` -/
theorem lem_psi_C : (∀ x y, phi l z (μ x y) = N06 (phi l z x) (phi l z y)) ∧
    ∀ x ∈ G.part 1, phi l z x = 0 := by
  have hB := lem_psi_B h l hl z hz
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · have e1 := (hB x y).1
    have e2 := (hB x y).2
    simp only [psi] at e1 e2
    ext <;> simp [phi, e1, e2]
  · ext
    · simp [phi, lext_odd l hx]
    · have := psi_odd l z hx
      simp only [psi] at this
      simp [phi, lext_odd l hx, this]

include h hl hz in
/-- `lem:psi` (D): `ψ = λ` on `𝔄_λ` -/
theorem lem_psi_D {u : V} (hu : u ∈ prsD μ (G.part 0) l) : psi l z u = lext G l u := by
  have hB := lem_psi_B h l hl z hz
  have hlz := lext_z h l z hz
  have hvz : ∀ v, lext G l (μ v z) = psi l z v ∧ psi l z (μ v z) = psi l z v := fun v => by
    have := hB v z; rw [hlz, mul_one] at this; exact this
  obtain ⟨k, hk⟩ := (mem_prs.1 hu) z
  rw [hz, one_smul] at hk
  let T : End K V := R μ z - 1
  have hT : ∀ v, lext G l (T v) = psi l z v - lext G l v ∧ psi l z (T v) = 0 := fun v => by
    have eT : T v = μ v z - v := by simp [T]
    rw [eT, map_sub, (hvz v).1]
    refine ⟨rfl, ?_⟩
    have : psi l z (μ v z - v) = psi l z (μ v z) - psi l z v := by simp [psi, map_sub]
    rw [this, (hvz v).2, sub_self]
  have key : ∀ m, 1 ≤ m → lext G l ((T ^ m) u) = (-1) ^ (m - 1) * (psi l z u - lext G l u) ∧
      psi l z ((T ^ m) u) = 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simpa using hT u
      · obtain ⟨ih1, ih2⟩ := ih hm'
        rw [(hT _).1, ih1, ih2]
        refine ⟨?_, (hT _).2⟩
        rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]; ring
  rcases Nat.eq_zero_or_pos k with rfl | hk'
  · simp at hk; subst hk; simp [psi]
  · have := (key k hk').1
    rw [show (T ^ k) u = 0 from hk, map_zero] at this
    have h1 : ((-1 : K) ^ (k - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have := (mul_eq_zero.1 this.symm).resolve_left h1
    exact sub_eq_zero.1 this

end psi

section thmC

variable (h : IsDNovSuper (0 : K) G)

open Classical in
/-- the nonzero roots -/
noncomputable def nzRoots : Finset (Module.Dual K (G.part 0)) := (sroots h).filter (· ≠ 0)

lemma exists_z {l : Module.Dual K (G.part 0)} (hl : l ≠ 0) : ∃ z : G.part 0, l z = 1 := by
  obtain ⟨z, hz⟩ : ∃ z, l z ≠ 0 := by by_contra hc; push Not at hc; exact hl (LinearMap.ext hc)
  exact ⟨(l z)⁻¹ • z, by simp [hz]⟩

open Classical in
/-- the chosen `z_l` with `l(z_l) = 1` -/
noncomputable def zOf (l : Module.Dual K (G.part 0)) : G.part 0 :=
  if hl : l = 0 then 0 else (exists_z hl).choose

lemma zOf_spec {l : Module.Dual K (G.part 0)} (hl : l ≠ 0) : l (zOf l) = 1 := by
  classical
  rw [zOf, dif_neg hl]; exact (exists_z hl).choose_spec

/-- the product of the homomorphisms `φ_i` -/
noncomputable def Phi : V →ₗ[K] (nzRoots h → K × K) :=
  LinearMap.pi fun l => phi (l : Module.Dual K (G.part 0)) (zOf (l : Module.Dual K (G.part 0)))

/-- `𝐍₀₆^r` with the coordinatewise product -/
def N06pow (ι : Type*) : Mult K (ι → K × K) :=
  LinearMap.mk₂ K (fun x y i => N06 (x i) (y i))
    (by intros; funext; simp [map_add]) (by intros; funext; simp)
    (by intros; funext; simp [map_add]) (by intros; funext; simp)

/-- `Rad(𝔄) = ⋂ ker φ_i` -/
noncomputable def RadB : Submodule K V := LinearMap.ker (Phi h)

/-- **Theorem C** (`prop:bicom` (B)) -/
theorem thm_C :
    IsGradedIdeal G (RadB h) ∧ G.part 1 ≤ RadB h ∧
    (∀ hcl : ∀ x ∈ RadB h, ∀ y ∈ RadB h, μ x y ∈ RadB h, IsRightNil (subMult μ (RadB h) hcl)) ∧
    (∀ J : Submodule K V, IsGradedIdeal G J →
      ∀ hcl : ∀ x ∈ J, ∀ y ∈ J, μ x y ∈ J, IsRightNil (subMult μ J hcl) → J ≤ RadB h) ∧
    (∀ x y, Phi h (μ x y) = N06pow (nzRoots h) (Phi h x) (Phi h y)) := by
  have hroot : ∀ l ∈ nzRoots h, prsD μ (G.part 0) l ≠ ⊥ ∧ l ≠ 0 := fun l hl => by
    simp only [nzRoots, Finset.mem_filter] at hl
    exact ⟨(mem_sroots h).1 hl.1, hl.2⟩
  have hC : ∀ l : nzRoots h, (∀ x y, phi l.1 (zOf l.1) (μ x y) = N06 (phi l.1 (zOf l.1) x) (phi l.1 (zOf l.1) y)) ∧
      ∀ x ∈ G.part 1, phi l.1 (zOf l.1) x = 0 := fun l =>
    lem_psi_C h l.1 (hroot l.1 l.2).1 (zOf l.1) (zOf_spec (hroot l.1 l.2).2)
  have hmul : ∀ x y, Phi h (μ x y) = N06pow (nzRoots h) (Phi h x) (Phi h y) := by
    intro x y; funext l; exact (hC l).1 x y
  have hodd : G.part 1 ≤ RadB h := fun x hx => by
    rw [RadB, LinearMap.mem_ker]; funext l; exact (hC l).2 x hx
  have hmemRad : ∀ x, x ∈ RadB h ↔ ∀ l : nzRoots h, phi l.1 (zOf l.1) x = 0 := fun x => by
    rw [RadB, LinearMap.mem_ker]; exact funext_iff.trans (by simp [Phi])
  have hideal : IsIdeal μ (RadB h) := by
    intro y x hx
    rw [hmemRad] at hx ⊢ ⊢
    refine ⟨fun l => ?_, ?_⟩
    · rw [(hC l).1, hx l]; simp
    · rw [hmemRad]; intro l; rw [(hC l).1, hx l]; simp
  have hgr : RadB h = RadB h ⊓ G.part 0 ⊔ RadB h ⊓ G.part 1 := by
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
    have hx1 := hodd h1
    have hx0 : x0 ∈ RadB h := by simpa using (RadB h).sub_mem hx hx1
    exact Submodule.add_mem_sup ⟨hx0, h0⟩ ⟨hx1, h1⟩
  refine ⟨⟨hideal, hgr⟩, hodd, fun hcl => ?_, fun J hJ hcl hJn => ?_, hmul⟩
  · refine rnil_graded_sub h hcl hgr fun x hx hx0 => nil_of_roots_zero h hx0 fun κ hκ => ?_
    by_cases hκ0 : κ = 0
    · rw [hκ0]; rfl
    · have hl : κ ∈ nzRoots h := by simp [nzRoots, hκ, hκ0]
      have := congrArg Prod.fst ((hmemRad x).1 hx ⟨κ, hl⟩)
      have e := lext_even (G := G) κ ⟨x, hx0⟩
      simp only at e
      rw [← e]; simpa [phi] using this
  · -- the largest right nilpotent graded ideal
    have hl0 : ∀ l : nzRoots h, ∀ x ∈ J, lext G l.1 x = 0 := by
      intro l x hx
      have hdec : x ∈ J ⊓ G.part 0 ⊔ J ⊓ G.part 1 := hJ.2 ▸ hx
      obtain ⟨x0, ⟨hx0J, h0⟩, x1, ⟨hx1J, h1⟩, rfl⟩ := Submodule.mem_sup.1 hdec
      rw [map_add, lext_odd l.1 h1, add_zero]
      by_contra hne
      obtain ⟨w, -, hw0, -, hwe⟩ := lem_snil_eigvec h l.1 (hroot l.1 l.2).1
      have hwJ : w ∈ J := by
        have := J.smul_mem (lext G l.1 x0)⁻¹ (hJ.1 w x0 hx0J).1
        rwa [hwe, smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      obtain ⟨k, hk⟩ := isNilpotent_R_of_rightNil hJn ⟨x0, hx0J⟩
      have hpow : ∀ m : ℕ, ((((R (subMult μ J hcl) ⟨x0, hx0J⟩) ^ m) ⟨w, hwJ⟩ : J) : V) =
          (lext G l.1 x0) ^ m • w := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', Module.End.mul_apply, R_apply, subMult_coe, ih, map_smul,
            LinearMap.smul_apply, hwe, smul_smul, pow_succ]
      have := hpow k
      rw [hk] at this
      simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
      exact hw0 ((smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hne))
    intro x hx
    rw [hmemRad]; intro l
    have h1 := hl0 l x hx
    have h2 : psi l.1 (zOf l.1) x = 0 := hl0 l _ (hJ.1 _ x hx).2
    ext <;> simp [phi, h1, h2, psi] at h2 ⊢ <;> simp [h1, h2]

end thmC

end DNov
