import Homometry.Groups
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# `P` embeds in `SU(3)`

`A = diag(ζ, ζ⁴, ζ²)`, `B e_j = e_{j+1}`; `rho : P →* SU(3)` with `rho (i,j) = Aⁱ Bʲ`.
-/

namespace Homometry
open Matrix Complex

noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

noncomputable def Amat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![ζ, ζ ^ 4, ζ ^ 2]
def Bmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if i = j + 1 then 1 else 0

theorem ζ_prim : IsPrimitiveRoot ζ 7 := by
  have := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  simpa [ζ] using this

theorem ζ_pow_seven : ζ ^ 7 = 1 := ζ_prim.pow_eq_one

theorem ζ_ne_zero : ζ ≠ 0 := ζ_prim.ne_zero (by norm_num)

theorem star_ζ_mul : ζ * star ζ = 1 := by
  have h : ‖ζ‖ = 1 := ζ_prim.norm'_eq_one (by norm_num)
  have h2 : ζ * (starRingEnd ℂ) ζ = (‖ζ‖ : ℂ) ^ 2 := Complex.mul_conj' ζ
  rw [h] at h2
  simpa using h2

theorem Amat_pow (n : ℕ) :
    Amat ^ n = Matrix.diagonal ![ζ ^ n, ζ ^ (4 * n), ζ ^ (2 * n)] := by
  rw [Amat, Matrix.diagonal_pow]
  congr 1
  ext i
  fin_cases i <;> simp [pow_mul]

theorem Amat_pow_seven : Amat ^ 7 = 1 := by
  rw [Amat_pow]
  have h1 : ζ ^ (4 * 7) = 1 := by rw [mul_comm, pow_mul, ζ_pow_seven, one_pow]
  have h2 : ζ ^ (2 * 7) = 1 := by rw [mul_comm, pow_mul, ζ_pow_seven, one_pow]
  rw [ζ_pow_seven, h1, h2, ← Matrix.diagonal_one]
  congr 1
  ext i; fin_cases i <;> simp

theorem Bmat_pow_three : Bmat ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bmat, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> decide

theorem B_A : Bmat * Amat = Amat ^ 2 * Bmat := by
  rw [Amat_pow]
  have h8 : ζ ^ 8 = ζ := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, pow_add, ζ_pow_seven]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bmat, Amat, Matrix.mul_apply, Matrix.diagonal_apply, h8]

theorem Amat_mem : Amat ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · simp only [Amat, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    have h4 : ζ ^ 4 * star (ζ ^ 4) = 1 := by rw [star_pow, ← mul_pow, star_ζ_mul, one_pow]
    have h2 : ζ ^ 2 * star (ζ ^ 2) = 1 := by rw [star_pow, ← mul_pow, star_ζ_mul, one_pow]
    fin_cases i
    · simpa using star_ζ_mul
    · simpa using h4
    · simpa using h2
  · rw [Amat, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc ζ * ζ ^ 4 * ζ ^ 2 = ζ ^ 7 := by ring
      _ = 1 := ζ_pow_seven

theorem Bmat_mem : Bmat ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Bmat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;> decide
  · rw [Matrix.det_fin_three]
    simp [Bmat]

theorem B_pow_A (u : ℕ) : Bmat * Amat ^ u = Amat ^ (2 * u) * Bmat := by
  induction u with
  | zero => simp
  | succ n ih =>
    calc Bmat * Amat ^ (n + 1) = (Bmat * Amat ^ n) * Amat := by rw [pow_succ, mul_assoc]
      _ = Amat ^ (2 * n) * (Bmat * Amat) := by rw [ih, mul_assoc]
      _ = Amat ^ (2 * (n + 1)) * Bmat := by
        rw [B_A, ← mul_assoc, ← pow_add]; congr 2

theorem Bpow_Apow (j u : ℕ) : Bmat ^ j * Amat ^ u = Amat ^ (2 ^ j * u) * Bmat ^ j := by
  induction j generalizing u with
  | zero => simp
  | succ n ih =>
    calc Bmat ^ (n + 1) * Amat ^ u = Bmat ^ n * (Bmat * Amat ^ u) := by rw [pow_succ, mul_assoc]
      _ = Bmat ^ n * (Amat ^ (2 * u) * Bmat) := by rw [B_pow_A]
      _ = (Bmat ^ n * Amat ^ (2 * u)) * Bmat := by rw [mul_assoc]
      _ = Amat ^ (2 ^ n * (2 * u)) * Bmat ^ n * Bmat := by rw [ih (2 * u)]
      _ = Amat ^ (2 ^ (n + 1) * u) * Bmat ^ (n + 1) := by
        rw [mul_assoc, ← pow_succ]; congr 2; ring

theorem Amat_pow_mod (n : ℕ) : Amat ^ (n % 7) = Amat ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 7, pow_add, pow_mul, Amat_pow_seven, one_pow, mul_one]

theorem Bmat_pow_mod (n : ℕ) : Bmat ^ (n % 3) = Bmat ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, Bmat_pow_three, one_pow, mul_one]

theorem Amat_pow_val (m : ℕ) : Amat ^ (((m : ZMod 7)).val) = Amat ^ m := by
  rw [ZMod.val_natCast]; exact Amat_pow_mod m

theorem Bmat_pow_val (m : ℕ) : Bmat ^ (((m : ZMod 3)).val) = Bmat ^ m := by
  rw [ZMod.val_natCast]; exact Bmat_pow_mod m

/-- Underlying matrix of `rho x`. -/
noncomputable def F (x : P) : Matrix (Fin 3) (Fin 3) ℂ := Amat ^ x.1.val * Bmat ^ x.2.val

theorem F_mem (x : P) : F x ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  Submonoid.mul_mem _ (Submonoid.pow_mem _ Amat_mem _) (Submonoid.pow_mem _ Bmat_mem _)

theorem F_mul (x y : P) : F (x * y) = F x * F y := by
  have h1 : (x * y).1 = (((x.1.val + 2 ^ x.2.val * y.1.val : ℕ)) : ZMod 7) := by
    rw [mul_def]; simp
  have h2 : (x * y).2 = (((x.2.val + y.2.val : ℕ)) : ZMod 3) := by
    rw [mul_def]; simp
  unfold F
  rw [h1, h2, Amat_pow_val, Bmat_pow_val, pow_add, pow_add]
  calc Amat ^ x.1.val * Amat ^ (2 ^ x.2.val * y.1.val) * (Bmat ^ x.2.val * Bmat ^ y.2.val)
      = Amat ^ x.1.val * (Amat ^ (2 ^ x.2.val * y.1.val) * Bmat ^ x.2.val) * Bmat ^ y.2.val := by
        simp only [mul_assoc]
    _ = Amat ^ x.1.val * (Bmat ^ x.2.val * Amat ^ y.1.val) * Bmat ^ y.2.val := by
        rw [Bpow_Apow]
    _ = _ := by simp only [mul_assoc]

noncomputable def rho : P →* Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  MonoidHom.mk' (fun x => ⟨F x, F_mem x⟩) (fun x y => Subtype.ext (F_mul x y))

theorem rho_coe (x : P) : ((rho x : Matrix.specialUnitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)
    = Amat ^ x.1.val * Bmat ^ x.2.val := rfl

theorem AB_apply (i j : ℕ) (hj : j < 3) (c : Fin 3) :
    (Amat ^ i * Bmat ^ j) 0 c = if c.val = (3 - j) % 3 then ζ ^ i else 0 := by
  rw [Amat_pow]
  interval_cases j <;> fin_cases c <;>
    simp [Bmat, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] <;> decide

theorem rho_injective : Function.Injective rho := by
  intro x y hxy
  have hv : Amat ^ x.1.val * Bmat ^ x.2.val = Amat ^ y.1.val * Bmat ^ y.2.val := by
    have := congrArg (fun z : Matrix.specialUnitaryGroup (Fin 3) ℂ =>
      (z : Matrix (Fin 3) (Fin 3) ℂ)) hxy
    exact this
  have hx1 := ZMod.val_lt x.1
  have hy1 := ZMod.val_lt y.1
  have hx2 : x.2.val < 3 := ZMod.val_lt x.2
  have hy2 : y.2.val < 3 := ZMod.val_lt y.2
  have key : ∀ c, (Amat ^ x.1.val * Bmat ^ x.2.val) 0 c = (Amat ^ y.1.val * Bmat ^ y.2.val) 0 c :=
    fun c => by rw [hv]
  have hz : ∀ n, ζ ^ n ≠ 0 := fun n => pow_ne_zero n ζ_ne_zero
  have hj : x.2.val = y.2.val := by
    by_contra hne
    have k := key ⟨(3 - x.2.val) % 3, by omega⟩
    rw [AB_apply _ _ hx2, AB_apply _ _ hy2, if_pos rfl, if_neg (by dsimp only; omega)] at k
    exact hz _ k
  have hi : x.1.val = y.1.val := by
    have k := key ⟨(3 - y.2.val) % 3, by omega⟩
    rw [AB_apply _ _ hx2, AB_apply _ _ hy2] at k
    simp only [hj, Fin.val_mk, eq_self_iff_true, ↓reduceIte] at k
    exact ζ_prim.pow_inj hx1 hy1 k
  exact Prod.ext (ZMod.val_injective _ hi) (ZMod.val_injective _ hj)

end Homometry

