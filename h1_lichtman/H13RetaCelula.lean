/-
# A reta do determinante e a célula de r de um passeio relativo   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3, bloco 2: peças para contar os passeios
  relativos sem perder o número de bases.

DEFINIÇÕES
  * `celH D K' H` : a célula ⌊K'·r_v⌋ de uma base v testemunha de H (caixas `fbox`).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `reta_det` : u primitivo, det(u, a) = det(u, b) ⟹ a = b + k·u.
  * `tauR_reta` : τ_r(b + k·u) = τ_r(b) + k·τ_r(u).
  * `piso_separa` : x = y + k·s, s ≥ 1/32, ⌊32x⌋ = ⌊32y⌋ ⟹ k = 0.
  * `rV_lt_one` : r_v < 1.
  * `tau_cel` : (HipSup, Y > 0, A > 0, N_y > 0, H ∈ HH, C_H ≠ 0, K' > 0, 32·4608·N·D·Y ≤ K')
        celH ≤ K'  e  1/32 ≤ τ_{celH/K'}(w_j) ≤ 16 + 1/32 para todo j.

HIPÓTESES (não provadas aqui)
  * `HipSup` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Dados de Lichtman §§9–11.
-/
import H13CotaUniforme
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. A reta dos vetores com determinante prescrito -/

/-- Com `u` primitivo, `det(u, a) = det(u, b)` dá `a = b + k·u`. -/
theorem reta_det {u a b : ℤ × ℤ} (hu : Int.gcd u.1 u.2 = 1) (e : detZ u a = detZ u b) :
    ∃ k : ℤ, a.1 = b.1 + k * u.1 ∧ a.2 = b.2 + k * u.2 := by
  have hbz := Int.gcd_eq_gcd_ab u.1 u.2
  rw [hu] at hbz
  push_cast at hbz
  set A := Int.gcdA u.1 u.2
  set B := Int.gcdB u.1 u.2
  unfold detZ at e
  refine ⟨A * (a.1 - b.1) + B * (a.2 - b.2), ?_, ?_⟩
  · linear_combination (a.1 - b.1) * hbz - B * e
  · linear_combination (a.2 - b.2) * hbz + A * e

theorem tauR_reta (r : ℝ) {u a b : ℤ × ℤ} {k : ℤ} (h1 : a.1 = b.1 + k * u.1) (h2 : a.2 = b.2 + k * u.2) :
    tauR r a = tauR r b + k * tauR r u := by
  unfold tauR
  rw [h1, h2]; push_cast; ring

/-- O piso de `32·τ` separa os pontos da reta quando `τ(u) ≥ 1/32`. -/
theorem piso_separa {x y s : ℝ} {k : ℤ} (hs : 1 / 32 ≤ s) (hx : x = y + k * s)
    (hf : ⌊32 * x⌋ = ⌊32 * y⌋) : k = 0 := by
  by_contra hk
  have h1 := Int.floor_le (32 * x)
  have h2 := Int.lt_floor_add_one (32 * x)
  have h3 := Int.floor_le (32 * y)
  have h4 := Int.lt_floor_add_one (32 * y)
  rw [hf] at h1 h2
  have hd : |32 * x - 32 * y| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk
    exact_mod_cast this
  have : 32 * x - 32 * y = 32 * k * s := by rw [hx]; ring
  rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32),
    abs_of_pos (by linarith : 0 < s)] at hd
  nlinarith

/-! ## 2. A célula de `r` de um passeio relativo -/

theorem rV_lt_one {v : ℕ × ℕ} (hx : 1 ≤ v.1) : rV v < 1 := by
  unfold rV
  haveI : NeZero v.1 := ⟨by omega⟩
  have h := ZMod.val_lt ((v.2 : ZMod v.1)⁻¹)
  have hv : (0 : ℝ) < v.1 := by exact_mod_cast (show 0 < v.1 by omega)
  rw [div_lt_one hv]
  exact_mod_cast h

section defsCel
variable (O)

open Classical in
/-- A célula `⌊K'·r⌋` de uma base testemunha do passeio relativo. -/
noncomputable def celH (Dd : ℝ) {N : ℕ} (K' : ℕ) (H : O.RelW N) : ℕ :=
  if h : ∃ v ∈ basePts (Dd * O.Y * O.M) O.N, fbox H.1 (Dd * O.Y * O.M) O.N v then
    ⌊(K' : ℝ) * rV (Classical.choose h)⌋₊ else 0

end defsCel

theorem tauR_um (r : ℝ) : tauR r (1, 0) = 1 := by unfold tauR; simp

/-- **Os τ na célula**: para `H ∈ HH` com `C_H ≠ 0` e `32·W ≤ K'`, `1/32 ≤ τ_{c/K'}(w_j) ≤ 16 + 1/32`
e `c ≤ K'`. -/
theorem tau_cel (HS : O.HipSup) {Dd : ℝ} {N : ℕ} (hY : 0 < O.Y) (hA : 0 < Dd * O.Y * O.M)
    (hB : 0 < O.N) {H : O.RelW N} (hH : H ∈ O.HH Dd N) (hCH : O.CH Dd H.2.1 H.2.2 H.1 ≠ 0)
    {K' : ℕ} (hK' : 0 < K') (hW : 32 * (4608 * N * Dd * O.Y) ≤ K') :
    O.celH Dd K' H ≤ K' ∧ ∀ j, 1 / 32 ≤ tauR ((O.celH Dd K' H : ℝ) / K') (H.1 j) ∧
      tauR ((O.celH Dd K' H : ℝ) / K') (H.1 j) ≤ 16 + 1 / 32 := by
  classical
  have had := admH_de_HH hH
  have hex : ∃ v ∈ basePts (Dd * O.Y * O.M) O.N, fbox H.1 (Dd * O.Y * O.M) O.N v := by
    unfold HH at hH
    obtain ⟨⟨v₀, f, g⟩, hm, rfl⟩ := Finset.mem_image.mp hH
    have hv := (Finset.mem_product.mp hm).1
    obtain ⟨hx, _, hcop⟩ := mem_basePts hv
    exact ⟨v₀, hv, fbox_de_passeio hx hcop hA hB f⟩
  have hcel : O.celH Dd K' H = ⌊(K' : ℝ) * rV (Classical.choose hex)⌋₊ := by
    unfold celH; rw [dif_pos hex]
  obtain ⟨hv, hfb⟩ := Classical.choose_spec hex
  set v := Classical.choose hex
  obtain ⟨hx, _, _⟩ := mem_basePts hv
  set r := rV v
  have hr0 : 0 ≤ r := rV_nonneg v
  have hr1 : r < 1 := rV_lt_one hx
  have hKr : (0 : ℝ) < K' := by exact_mod_cast hK'
  rw [hcel]
  set c := ⌊(K' : ℝ) * r⌋₊
  have hc1 : (c : ℝ) ≤ K' * r := Nat.floor_le (by positivity)
  have hc2 : K' * r < c + 1 := Nat.lt_floor_add_one _
  have hcK : c ≤ K' := by
    have : (c : ℝ) ≤ K' := by nlinarith
    exact_mod_cast this
  refine ⟨hcK, fun j => ?_⟩
  obtain ⟨h0, _⟩ := CH_ne hCH
  have hxr : (0 : ℝ) < v.1 := by exact_mod_cast (show 0 < v.1 by omega)
  have hb0 := hfb 0
  rw [h0, tauR_um, mul_one] at hb0
  have hbj := hfb j
  have hw2 := w2_cota HS hY hA hB had hCH hv hfb j
  have tlo : 1 / 16 ≤ tauR r (H.1 j) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have : Dd * O.Y * O.M ≤ v.1 * tauR r (H.1 j) := hbj.1
    nlinarith [hb0.2.1]
  have thi : tauR r (H.1 j) ≤ 16 := by
    have : v.1 * tauR r (H.1 j) ≤ 16 * (Dd * O.Y * O.M) := hbj.2.1
    by_contra hcon
    push_neg at hcon
    nlinarith [hb0.1]
  have hdel : |tauR ((c : ℝ) / K') (H.1 j) - tauR r (H.1 j)| ≤ 1 / 32 := by
    have e : tauR ((c : ℝ) / K') (H.1 j) - tauR r (H.1 j) = ((c : ℝ) / K' - r) * ((H.1 j).2 : ℝ) := by
      unfold tauR; ring
    rw [e, abs_mul]
    have d1 : |(c : ℝ) / K' - r| ≤ 1 / K' := by
      have e2 : (c : ℝ) / K' - r = ((c : ℝ) - K' * r) / K' := by field_simp
      rw [e2, abs_div, abs_of_pos hKr]
      apply div_le_div_of_nonneg_right _ hKr.le
      rw [abs_le]; constructor <;> linarith
    have hW0 : 0 ≤ 4608 * (N : ℝ) * Dd * O.Y := le_trans (abs_nonneg _) hw2
    calc |(c : ℝ) / K' - r| * |(((H.1 j).2 : ℤ) : ℝ)|
        ≤ (1 / K') * (4608 * N * Dd * O.Y) :=
          mul_le_mul d1 hw2 (abs_nonneg _) (by positivity)
      _ ≤ 1 / 32 := by
          rw [show (1 / (K' : ℝ)) * (4608 * N * Dd * O.Y) = (4608 * N * Dd * O.Y) / K' by ring,
            div_le_iff₀ hKr]
          linarith
  rw [abs_le] at hdel
  constructor <;> linarith [hdel.1, hdel.2]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.reta_det
#print axioms H1Lichtman.DadosOp.piso_separa
#print axioms H1Lichtman.DadosOp.tau_cel
