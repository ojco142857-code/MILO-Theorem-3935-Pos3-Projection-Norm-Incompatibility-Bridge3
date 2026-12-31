import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Teorema #3935 de MILO (`tresMenos`)
Origen: `FORMAL_N3/Rigidez8567.lean`.
Fecha de certificación: 2026-12-31 (Honda, Tolima, Colombia).
-/

namespace Teorema3935TresMenos
set_option maxHeartbeats 2500000

structure Eje (P x y : ℤ) : Prop where
  hi : 25 ≤ P
  odd : P % 2 = 1
  norm : x ^ 2 + y ^ 2 = P ^ 2
  prim : IsCoprime x y

private lemma inv {P x y : ℤ} (h : Eje P x y) : IsCoprime P (4 * x ^ 2) := by
  have hc : IsCoprime P 2 := ⟨1, -(P / 2), by have := h.odd; omega⟩
  have hx : IsCoprime P x := by
    obtain ⟨u, v, e⟩ := h.prim
    exact ⟨v ^ 2 * P, u ^ 2 * x + 2 * u * v * y - v ^ 2 * x,
      by linear_combination (u * x + v * y + 1) * e - v ^ 2 * h.norm⟩
  rw [show (4 : ℤ) = 2 * 2 by decide]
  exact (hc.mul_right hc).mul_right hx.pow_right

private lemma minimo {P x y k : ℤ} (h : Eje P x y)
    (d : P ∣ 4 * x ^ 2 * k) (e : k ^ 2 * P ^ 2 ≤ 500 * P ^ 2) : k = 0 := by
  obtain ⟨t, et⟩ := (inv h).dvd_of_dvd_mul_left d
  by_contra hk
  have ht : t ≠ 0 := by intro hh; rw [hh, mul_zero] at et; contradiction
  have ht1 : 1 ≤ t ^ 2 := by have := sq_pos_of_ne_zero ht; omega
  have hk1 : P ^ 2 ≤ k ^ 2 := by
    rw [et, mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) ht1
  have hp : 500 < P ^ 2 := by nlinarith [h.hi]
  exact (not_lt.mpr e) (mul_lt_mul_of_pos_right (hp.trans_le hk1) (by omega))

private lemma ortogonal {a b c d : ℤ} (h : IsCoprime a b) (f : a * d = b * c) :
    ∃ k : ℤ, c = k * a ∧ d = k * b := by
  obtain ⟨m, n, e⟩ := h
  exact ⟨m * c + n * d, by linear_combination -c * e - n * f,
    by linear_combination -d * e + m * f⟩

private lemma vector {P x y U V A B : ℤ} (h : Eje P x y) (f : V * x + U * y = B * x + A * y) :
    ∃ k : ℤ, U = A + k * x ∧ V = B - k * y := by
  obtain ⟨k, u, v⟩ := ortogonal h.prim (c := U - A) (d := B - V) (by linarith)
  exact ⟨k, by linarith, by linarith⟩

private lemma limite {P x y U V A B k : ℤ} (h : Eje P x y)
    (e : U = A + k * x) (f : V = B - k * y)
    (a : U ^ 2 + V ^ 2 ≤ 25 * P ^ 2) (b : A ^ 2 + B ^ 2 ≤ 49 * P ^ 2) :
    k ^ 2 * P ^ 2 ≤ 148 * P ^ 2 := by
  have ee : k ^ 2 * P ^ 2 = 2 * (U ^ 2 + V ^ 2) + 2 * (A ^ 2 + B ^ 2) - (U + A) ^ 2 - (V + B) ^ 2 := by
    rw [e, f, ← h.norm]; ring
  linarith only [ee, a, b, sq_nonneg (U + A), sq_nonneg (V + B)]

private lemma desplaza {P x y k : ℤ} (h : Eje P x y) (he : k ^ 2 * P ^ 2 ≤ 148 * P ^ 2)
    (hd : P ∣ 4 * x ^ 2 * (k - 3)) : k = 3 := by
  have := minimo h hd (by nlinarith only [he, sq_nonneg ((k + 3) * P), sq_nonneg P])
  omega

private lemma posP {P x y : ℤ} (h : Eje P x y) : P ≠ 0 := by have := h.hi; omega

theorem tresMenos {P x y U V : ℤ} (h : Eje P x y)
    (f : V * x + U * y = (2 * y) * x + (3 * P) * y)
    (n : U ^ 2 + V ^ 2 = (P) ^ 2 + (2 * y) ^ 2) : False := by
  obtain ⟨k, u, v⟩ := vector h f
  have e := limite h u v
    (by nlinarith only [n, h.norm, sq_nonneg x, sq_nonneg y, sq_nonneg (P + x), sq_nonneg (P - x), sq_nonneg P])
    (by nlinarith only [h.norm, sq_nonneg x, sq_nonneg y, sq_nonneg (P + x), sq_nonneg (P - x), sq_nonneg P])
  rw [u, v] at n
  have d : P ∣ 4 * x ^ 2 * k := by
    refine ⟨-(P * k ^ 2 - 4 * P * k + 8 * P + 6 * k * x), ?_⟩
    linear_combination n - (k ^ 2 - 4 * k) * h.norm
  have ek : k = 0 := minimo h d (by linarith [sq_nonneg P])
  rw [ek] at n
  have bad : 8 * P ^ 2 = 0 := by linear_combination n - (0 ^ 2 - 4 * 0) * h.norm
  have := h.hi; nlinarith

end Teorema3935TresMenos
