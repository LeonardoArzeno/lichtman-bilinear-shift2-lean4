/-
# A GRH da OpenAI como hipótese; não anulação; cotas em Re s > 1   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "use a GRH da openai para provar a Prop81". Este é o primeiro arquivo dessa prova:
  o enunciado da GRH, a não anulação de L(s, χ) em Re s > 1/2 para χ primitivo, a troca de χ pelo
  caráter primitivo nos inteiros coprimos com o módulo, e as cotas |L(s, χ)| ≤ ζ(σ), |1/L(s, χ)| ≤ ζ(σ)
  em Re s = σ > 1.

DEFINIÇÕES
  zerosTriviais χ : cópia literal de `OAI.NumberTheory.GRH.trivialZeros` (openai/math,
                    lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean).
  GRH             : o enunciado de `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` (mesmo arquivo):
                    para q ≥ 1, χ primitivo mod q, L(s, χ) = 0 e s fora dos zeros triviais ⟹ Re s = 1/2.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `zerosTriviais_nonpos` : todo zero trivial é ≤ 0.
  * `GRH.LFunction_ne_zero`: GRH, χ primitivo, Re s > 1/2 ⟹ L(s, χ) ≠ 0.
  * `char_eq_primitivo`    : mdc(d, q) = 1 ⟹ χ(d) = χ*(d), χ* o caráter primitivo de χ.
  * `tsum_rpow_le`         : Σ_{n≥1} n^{−σ} ≤ 1 + 1/(σ − 1) para σ > 1.
  * `norm_LSeries_le`      : |f| ≤ 1 ⟹ |Σ f(n) n^{−s}| ≤ 1 + 1/(σ − 1).
  * `norm_LFunction_le`, `norm_inv_LFunction_le` : |L(s, χ)| e |1/L(s, χ)| ≤ 1 + 1/(σ − 1), σ > 1.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados (a GRH entra como argumento `GRH`).

DE ONDE VÊM AS HIPÓTESES
  * `GRH`: provada em Lean no repositório openai/math (família 384, commit de 12/12/2026, Lean v4.34.1),
    segundo a documentação lean/docs/384.md; o enunciado aqui é o do arquivo de comparação deles.
-/
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic

open Complex

namespace H1Lichtman

open Classical in
/-- Os zeros triviais de `L(s, χ)` (cópia literal de `OAI.NumberTheory.GRH.trivialZeros`). -/
noncomputable def zerosTriviais {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ)} else
    if χ.Odd then {-2 * n - 1 | (n : ℕ)} else {-2 * n | (n : ℕ)}

/-- **GRH para caracteres primitivos**: o enunciado de
`OAI.NumberTheory.GRH.generalized_riemann_hypothesis` (openai/math). -/
def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
    χ.LFunction s = 0 → s ∉ Int.cast '' zerosTriviais χ → s.re = 1 / 2

theorem zerosTriviais_nonpos {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℤ}
    (hn : n ∈ zerosTriviais χ) : n ≤ 0 := by
  unfold zerosTriviais at hn
  split_ifs at hn
  · obtain ⟨m, rfl⟩ := hn; omega
  · obtain ⟨m, rfl⟩ := hn; omega
  · obtain ⟨m, rfl⟩ := hn; omega

/-- **GRH ⟹ L(s, χ) ≠ 0 em Re s > 1/2** para χ primitivo. -/
theorem GRH.LFunction_ne_zero (hG : GRH) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 / 2 < s.re) : χ.LFunction s ≠ 0 := by
  intro h0
  have hnt : s ∉ Int.cast '' zerosTriviais χ := by
    rintro ⟨n, hn, rfl⟩
    have h1 := zerosTriviais_nonpos χ hn
    have h2 : ((n : ℂ)).re = (n : ℝ) := by simp
    rw [h2] at hs
    have h3 : (n : ℝ) ≤ 0 := by exact_mod_cast h1
    linarith
  have := hG q χ hχ s h0 hnt
  linarith

/-- Nos inteiros coprimos com o módulo, χ coincide com o caráter primitivo associado. -/
theorem char_eq_primitivo {q : ℕ} (χ : DirichletCharacter ℂ q) {d : ℕ} (hd : Nat.Coprime d q) :
    χ (d : ZMod q) = χ.primitiveCharacter (d : ZMod χ.conductor) := by
  have hc : IsCoprime (d : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hd
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter
    (DirichletCharacter.conductor_dvd_level χ) hc
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  simpa using h

/-! ## Cotas em Re s > 1 -/

theorem desig_chave {σ : ℝ} (hσ : 1 < σ) {N : ℝ} (hN : 1 ≤ N) :
    (σ - 1) * (N + 1) ^ (-σ) ≤ N ^ (1 - σ) - (N + 1) ^ (1 - σ) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N + 1 := by linarith
  -- log(1 + 1/N) ≥ 1/(N+1)
  have hlog : 1 / (N + 1) ≤ Real.log ((N + 1) / N) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < N / (N + 1) by positivity)
    have h2 : Real.log (N / (N + 1)) = -Real.log ((N + 1) / N) := by
      rw [← Real.log_inv, inv_div]
    have h3 : N / (N + 1) - 1 = -(1 / (N + 1)) := by field_simp; ring
    linarith
  -- ((N+1)/N)^(σ-1) ≥ 1 + (σ-1)/(N+1)
  have hexp : 1 + (σ - 1) * (1 / (N + 1)) ≤ ((N + 1) / N) ^ (σ - 1) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have := Real.add_one_le_exp (Real.log ((N + 1) / N) * (σ - 1))
    nlinarith
  -- N^(1-σ) = (N+1)^(1-σ) · ((N+1)/N)^(σ-1)
  have e1 : N ^ (1 - σ) = (N + 1) ^ (1 - σ) * ((N + 1) / N) ^ (σ - 1) := by
    rw [Real.div_rpow hN1.le hN0.le, ← mul_div_assoc, ← Real.rpow_add hN1]
    rw [show 1 - σ + (σ - 1) = (0 : ℝ) by ring, Real.rpow_zero, one_div,
      ← Real.rpow_neg hN0.le]
    ring_nf
  have e2 : (N + 1) ^ (1 - σ) * (1 / (N + 1)) = (N + 1) ^ (-σ) := by
    rw [show (1 : ℝ) - σ = -σ + 1 by ring, Real.rpow_add_one hN1.ne']
    field_simp
  have hpos : 0 ≤ (N + 1) ^ (1 - σ) := Real.rpow_nonneg hN1.le _
  rw [e1]
  have := mul_le_mul_of_nonneg_left hexp hpos
  nlinarith [e2]

theorem soma_rpow_le {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-σ)
      ≤ 1 + (1 - ((N : ℝ) + 1) ^ (1 - σ)) / (σ - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hk := desig_chave hσ (N := (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hs : 0 < σ - 1 := by linarith
    push_cast
    have e : (1 - ((n : ℝ) + 1 + 1) ^ (1 - σ)) / (σ - 1)
        = (1 - ((n : ℝ) + 1) ^ (1 - σ)) / (σ - 1) +
          (((n : ℝ) + 1) ^ (1 - σ) - ((n : ℝ) + 1 + 1) ^ (1 - σ)) / (σ - 1) := by
      field_simp; ring
    rw [e]
    have : ((n : ℝ) + 1 + 1) ^ (-σ) ≤
        (((n : ℝ) + 1) ^ (1 - σ) - ((n : ℝ) + 1 + 1) ^ (1 - σ)) / (σ - 1) := by
      rw [le_div_iff₀ hs]; linarith
    linarith

theorem summable_rpow {σ : ℝ} (hσ : 1 < σ) : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
  have h := (Real.summable_nat_rpow (p := -σ)).mpr (by linarith)
  exact (summable_nat_add_iff 1).mpr h |>.congr fun n => by push_cast; rfl

theorem tsum_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hs : 0 < σ - 1 := by linarith
  refine Real.tsum_le_of_sum_range_le (fun n => Real.rpow_nonneg (by positivity) _) fun N => ?_
  rcases N with _ | N
  · simp; positivity
  · refine (soma_rpow_le hσ N).trans ?_
    have : 0 ≤ ((N : ℝ) + 1) ^ (1 - σ) := Real.rpow_nonneg (by positivity) _
    have : (1 - ((N : ℝ) + 1) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
      div_le_div_of_nonneg_right (by linarith) hs.le
    linarith

/-- `|Σ f(n) n^{-s}| ≤ 1 + 1/(σ − 1)` quando `|f| ≤ 1`. -/
theorem norm_LSeries_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum := summable_rpow hs
  have hb : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ (fun m : ℕ => if m = 0 then (0 : ℝ) else
      ((m : ℝ)) ^ (-s.re)) n := by
    intro n
    rcases n with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, if_false, LSeries.norm_term_eq, if_false]
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hn _), Real.rpow_neg hn.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hn _).ne']
      exact hf _
  have hsum' : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else ((m : ℝ)) ^ (-s.re)) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine hsum.congr fun n => ?_
    simp
  have hsn : Summable (fun n => ‖LSeries.term f s n‖) :=
    hsum'.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have h1 : ‖LSeries f s‖ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ)) ^ (-s.re)) := by
    unfold LSeries
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb hsum')
  have h2 : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ)) ^ (-s.re))
      = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) := by
    rw [hsum'.tsum_eq_zero_add]
    simp
  rw [h2] at h1
  exact h1.trans (tsum_rpow_le hs)

theorem norm_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact norm_LSeries_le (fun n => DirichletCharacter.norm_le_one χ _) hs

theorem norm_inv_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖(χ.LFunction s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne : LSeries (fun n => χ n) s ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
  have e : (LSeries (fun n => χ n) s)⁻¹ = LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s := by
    rw [inv_eq_of_mul_eq_one_right h]
    rfl
  rw [e]
  refine norm_LSeries_le (fun n => ?_) hs
  rw [norm_mul]
  have h1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
  have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  nlinarith [norm_nonneg (χ (n : ZMod q)), norm_nonneg ((ArithmeticFunction.moebius n : ℤ) : ℂ)]

end H1Lichtman

#print axioms H1Lichtman.GRH.LFunction_ne_zero
#print axioms H1Lichtman.char_eq_primitivo
#print axioms H1Lichtman.tsum_rpow_le
#print axioms H1Lichtman.norm_LFunction_le
#print axioms H1Lichtman.norm_inv_LFunction_le
