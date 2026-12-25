import DNov.Env
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# §6.1: Proposition `prop:UN`: `U(𝐍(𝓕,d)) ≅ K ⊕ M₂(𝓕)`

`φ = (trivial representation, regular representation) : U → K × M₂(𝓕)`, where the regular
representation is written in columns `(α,β)ᵀ`: `L_{(a,b)} = [[0, db], [0, a]]`,
`R_{(c,e)} = [[0, de], [e, 0]]`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Matrix

variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] {d : F}

/-- the regular representation, left part -/
def Lreg (d : F) : (F × F) →ₗ[K] Matrix (Fin 2) (Fin 2) F where
  toFun x := !![0, d * x.2; 0, x.1]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_smul_comm]

/-- the regular representation, right part -/
def Rreg (d : F) : (F × F) →ₗ[K] Matrix (Fin 2) (Fin 2) F where
  toFun y := !![0, d * y.2; y.2, 0]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_smul_comm]

@[simp] lemma Lreg_apply (x : F × F) : Lreg (K := K) d x = !![0, d * x.2; 0, x.1] := rfl
@[simp] lemma Rreg_apply (y : F × F) : Rreg (K := K) d y = !![0, d * y.2; y.2, 0] := rfl

/-- the regular representation of `U(𝐍(𝓕,d))` -/
def phiReg (d : F) : Env (NF (K := K) F d) →ₐ[K] Matrix (Fin 2) (Fin 2) F :=
  RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K ((Lreg d).coprod (Rreg d)), by
    intro a b hab
    induction hab with
    | m1 x y =>
      simp only [rT, TensorAlgebra.lift_ι_apply, map_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    | m2 x y =>
      simp only [lT, rT, TensorAlgebra.lift_ι_apply, map_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
    | m3 x y =>
      simp only [lT, rT, TensorAlgebra.lift_ι_apply, map_mul, map_add, map_sub]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
    | m4 x y =>
      simp only [lT, TensorAlgebra.lift_ι_apply, map_mul, map_sub]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring⟩

/-- the trivial representation -/
def phiTriv (d : F) : Env (NF (K := K) F d) →ₐ[K] K :=
  RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K 0, by
    intro a b hab
    induction hab with
    | m1 x y => simp [rT]
    | m2 x y => simp [lT, rT]
    | m3 x y => simp [lT, rT]
    | m4 x y => simp [lT]⟩

lemma phiReg_l (x : F × F) : phiReg (K := K) d (lU _ x) = !![0, d * x.2; 0, x.1] := by
  simp [phiReg, lU_def, lT]
lemma phiReg_r (y : F × F) : phiReg (K := K) d (rU _ y) = !![0, d * y.2; y.2, 0] := by
  simp [phiReg, rU_def, rT]
lemma phiTriv_l (x : F × F) : phiTriv (K := K) d (lU _ x) = 0 := by simp [phiTriv, lU_def, lT]
lemma phiTriv_r (y : F × F) : phiTriv (K := K) d (rU _ y) = 0 := by simp [phiTriv, rU_def, rT]

end DNov
