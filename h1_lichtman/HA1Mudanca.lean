/-
# Lema A.1 de Lü–Wang–Wu, parte 2: para u fixo, a contagem é uma hipérbole torcida   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "podemos tentar formalizar o lema A.1?" — "o Lema A.1 de Lü–Wang–Wu".
  Segundo passo: fixado u ≡ u₀ (mod S), a parte de `contaA1` (H13LemaA1) com esse u é uma
  contagem `hipTorc` (HA1Hiperbole) com módulo u·mdc(u, S).

DEFINIÇÕES
  fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u = #{v ∈ [1, ⌊16B₀⌋] : mdc(u, v) = 1, v/B₀ ∈ [a₂, b₂],
                                    c/u ∈ [a₃, b₃], g ≡ g₀ (mod S)},
      com (c, d) a completação normalizada de (u, v) (`cA`, `dA` de H13LemaA1).
  S₁ = mdc(u, S), S₂ = S/S₁; u₀, c₀, v₀, d₀ = representantes em [0, S) das entradas de g₀.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `mudanca` : se r·γ ≡ 1 (mod q) e s | q, os pares (c, v) de uma caixa com c·v ≡ w (mod q),
    c ≡ c₂ e v ≡ v₂ (mod r), v ≡ v₁ (mod s) são, pela troca c = c₂ + r(x − γc₂),
    v = v₂ + r(y − γv₂), os pontos de `hipTorc q s (γ²w) (γv₁)` na caixa transformada.
  * `contaA1_soma` : contaA1 = Σ_{u ≤ 16A, u/A ∈ [a₁, b₁]} fibraA1 … u.
  * `cA_unico` : se 0 ≤ c < u e u | 1 + c·v, então c = cA(u, v).
  * `fatos_S12` : S = S₁·S₂, mdc(S₁, S₂) = 1, S₁ | u, mdc(u, S₂) = 1 (S livre de quadrados).
  * `v0_S1` : se u ≡ u₀ (mod S), então c₀·v₀ ≡ −1 (mod S₁) e v₀ é invertível mod S₁.
  * `ida`, `volta`, `fibra_pares` : para u ≥ 2, u ≡ u₀ (mod S), B₀ > 0, 1 ≤ a₂, b₂ ≤ 16,
    0 ≤ a₃, b₃ ≤ 1, fibraA1 … u = #{(c, v) ∈ [a₃u, b₃u] × [a₂B₀, b₂B₀] :
      c·v ≡ u·d₀ − 1 (mod u·S₁), c ≡ c₀ e v ≡ v₀ (mod S₂), v ≡ v₀ (mod S₁)}.
  * `fibra_cota` : sob as mesmas hipóteses e a₂ ≤ b₂, a₃ ≤ b₃, existe y com mdc(y, S₁) = 1 e
      |fibraA1 … u − nUnid(uS₁, S₁, y)/(uS₁)²·((b₃ − a₃)u/S₂)·((b₂ − a₂)B₀/S₂)|
        ≤ Etorc(uS₁, S₁, (b₂ − a₂)B₀/S₂).

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * `hipTorc_cota` vem de HA1Hiperbole (cota de Estermann da PaperLib). A redução segue a prova
    do Lema A.1 em Lü–Wang–Wu (arXiv 2610.20242, Apêndice A: o conjunto R_u e a divisão
    S = S₁·S₂).
-/
import HA1Hiperbole
import H13LemaA1
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. Mudança de variáveis: uma progressão módulo `r`, `mdc(r, q) = 1`, sai da contagem -/

theorem mudanca {q r s : ℕ} (hr : 1 ≤ r) (hsq : s ∣ q) {γ : ℤ}
    (hγ : (r : ℤ) * γ ≡ 1 [ZMOD q]) (c₂ v₂ v₁ w : ℤ) (α₁ β₁ α₂ β₂ : ℝ) :
    ((Icc ⌈α₁⌉ ⌊β₁⌋ ×ˢ Icc ⌈α₂⌉ ⌊β₂⌋).filter fun p : ℤ × ℤ =>
        p.1 * p.2 ≡ w [ZMOD q] ∧ p.1 ≡ c₂ [ZMOD r] ∧ p.2 ≡ v₂ [ZMOD r] ∧
          p.2 ≡ v₁ [ZMOD s]).card =
      hipTorc q s (γ ^ 2 * w) (γ * v₁)
        ((α₁ - c₂) / r + γ * c₂) ((β₁ - c₂) / r + γ * c₂)
        ((α₂ - v₂) / r + γ * v₂) ((β₂ - v₂) / r + γ * v₂) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hγs : (r : ℤ) * γ ≡ 1 [ZMOD s] := hγ.of_dvd (Int.natCast_dvd_natCast.mpr hsq)
  have he : (q : ℤ) ∣ 1 - r * γ := Int.modEq_iff_dvd.mp hγ
  have hes : (s : ℤ) ∣ 1 - r * γ := Int.modEq_iff_dvd.mp hγs
  unfold hipTorc
  refine card_nbij' (fun p => ((p.1 - c₂) / r + γ * c₂, (p.2 - v₂) / r + γ * v₂))
    (fun p => (c₂ + r * (p.1 - γ * c₂), v₂ + r * (p.2 - γ * v₂))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc] at hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc, mem_filter]
    obtain ⟨⟨⟨hc1, hc2⟩, hv1, hv2⟩, hcv, hcc, hvv, hvs⟩ := hp
    obtain ⟨t₁, ht₁⟩ : (r : ℤ) ∣ p.1 - c₂ := Int.ModEq.dvd hcc.symm
    obtain ⟨t₂, ht₂⟩ : (r : ℤ) ∣ p.2 - v₂ := Int.ModEq.dvd hvv.symm
    have e1 : (p.1 - c₂) / r = t₁ := by rw [ht₁]; exact Int.mul_ediv_cancel_left _ hrZ
    have e2 : (p.2 - v₂) / r = t₂ := by rw [ht₂]; exact Int.mul_ediv_cancel_left _ hrZ
    rw [e1, e2]
    have hp1 : p.1 = c₂ + r * t₁ := by linarith
    have hp2 : p.2 = v₂ + r * t₂ := by linarith
    have hp1R : (p.1 : ℝ) = c₂ + r * t₁ := by exact_mod_cast hp1
    have hp2R : (p.2 : ℝ) = v₂ + r * t₂ := by exact_mod_cast hp2
    have a1 : α₁ ≤ (p.1 : ℝ) := Int.ceil_le.mp hc1
    have a2 : (p.1 : ℝ) ≤ β₁ := Int.le_floor.mp hc2
    have a3 : α₂ ≤ (p.2 : ℝ) := Int.ceil_le.mp hv1
    have a4 : (p.2 : ℝ) ≤ β₂ := Int.le_floor.mp hv2
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Int.ceil_le]; push_cast
      have : (α₁ - c₂) / r ≤ (t₁ : ℝ) := by rw [div_le_iff₀ hr0]; nlinarith
      linarith
    · rw [Int.le_floor]; push_cast
      have : (t₁ : ℝ) ≤ (β₁ - c₂) / r := by rw [le_div_iff₀ hr0]; nlinarith
      linarith
    · rw [Int.ceil_le]; push_cast
      have : (α₂ - v₂) / r ≤ (t₂ : ℝ) := by rw [div_le_iff₀ hr0]; nlinarith
      linarith
    · rw [Int.le_floor]; push_cast
      have : (t₂ : ℝ) ≤ (β₂ - v₂) / r := by rw [le_div_iff₀ hr0]; nlinarith
      linarith
    · -- y ≡ γ v₁ (mod s)
      have hd : (s : ℤ) ∣ v₁ - p.2 := Int.ModEq.dvd hvs
      apply Int.modEq_iff_dvd.mpr
      have key : γ * v₁ - (t₂ + γ * v₂) = γ * (v₁ - p.2) + (1 - r * γ) * (γ * v₂ - (t₂ + γ * v₂)) := by
        rw [hp2]; ring
      rw [key]
      exact dvd_add (hd.mul_left _) (hes.mul_right _)
    · -- x y ≡ γ² w (mod q)
      have hd : (q : ℤ) ∣ w - p.1 * p.2 := Int.ModEq.dvd hcv
      apply Int.modEq_iff_dvd.mpr
      set x := t₁ + γ * c₂
      set y := t₂ + γ * v₂
      set e := 1 - (r : ℤ) * γ
      have key : γ ^ 2 * w - x * y = γ ^ 2 * (w - p.1 * p.2) +
          e * (γ ^ 2 * (r * x * v₂ + c₂ * r * y + c₂ * v₂ * e) + (e - 2) * x * y) := by
        rw [hp1, hp2]; ring
      rw [key]
      exact dvd_add (hd.mul_left _) (he.mul_right _)
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc, mem_filter] at hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc]
    obtain ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hys⟩, hxy⟩ := hp
    have a1 : (α₁ - c₂) / r + γ * c₂ ≤ (p.1 : ℝ) := Int.ceil_le.mp hx1
    have a2 : (p.1 : ℝ) ≤ (β₁ - c₂) / r + γ * c₂ := Int.le_floor.mp hx2
    have a3 : (α₂ - v₂) / r + γ * v₂ ≤ (p.2 : ℝ) := Int.ceil_le.mp hy1
    have a4 : (p.2 : ℝ) ≤ (β₂ - v₂) / r + γ * v₂ := Int.le_floor.mp hy2
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
    · rw [Int.ceil_le]; push_cast
      have : (α₁ - c₂) / r ≤ (p.1 : ℝ) - γ * c₂ := by linarith
      rw [div_le_iff₀ hr0] at this; nlinarith
    · rw [Int.le_floor]; push_cast
      have : (p.1 : ℝ) - γ * c₂ ≤ (β₁ - c₂) / r := by linarith
      rw [le_div_iff₀ hr0] at this; nlinarith
    · rw [Int.ceil_le]; push_cast
      have : (α₂ - v₂) / r ≤ (p.2 : ℝ) - γ * v₂ := by linarith
      rw [div_le_iff₀ hr0] at this; nlinarith
    · rw [Int.le_floor]; push_cast
      have : (p.2 : ℝ) - γ * v₂ ≤ (β₂ - v₂) / r := by linarith
      rw [le_div_iff₀ hr0] at this; nlinarith
    · -- c v ≡ w (mod q)
      have hd : (q : ℤ) ∣ γ ^ 2 * w - p.1 * p.2 := Int.ModEq.dvd hxy
      apply Int.modEq_iff_dvd.mpr
      set e := 1 - (r : ℤ) * γ
      have key : w - (c₂ + r * (p.1 - γ * c₂)) * (v₂ + r * (p.2 - γ * v₂)) =
          r ^ 2 * (γ ^ 2 * w - p.1 * p.2) +
            e * ((2 - e) * w - (r * p.1 * v₂ + c₂ * r * p.2 + c₂ * v₂ * e)) := by
        ring
      rw [key]
      exact dvd_add (hd.mul_left _) (he.mul_right _)
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨-(p.1 - γ * c₂), by ring⟩
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨-(p.2 - γ * v₂), by ring⟩
    · -- v ≡ v₁ (mod s)
      have hd : (s : ℤ) ∣ γ * v₁ - p.2 := Int.ModEq.dvd hys
      apply Int.modEq_iff_dvd.mpr
      set e := 1 - (r : ℤ) * γ
      have key : v₁ - (v₂ + r * (p.2 - γ * v₂)) = r * (γ * v₁ - p.2) + e * (v₁ - v₂) := by
        ring
      rw [key]
      exact dvd_add (hd.mul_left _) (hes.mul_right _)
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc] at hp
    obtain ⟨_, _, hcc, hvv, _⟩ := hp
    obtain ⟨t₁, ht₁⟩ : (r : ℤ) ∣ p.1 - c₂ := Int.ModEq.dvd hcc.symm
    obtain ⟨t₂, ht₂⟩ : (r : ℤ) ∣ p.2 - v₂ := Int.ModEq.dvd hvv.symm
    have e1 : (p.1 - c₂) / r = t₁ := by rw [ht₁]; exact Int.mul_ediv_cancel_left _ hrZ
    have e2 : (p.2 - v₂) / r = t₂ := by rw [ht₂]; exact Int.mul_ediv_cancel_left _ hrZ
    simp only [e1, e2]
    ext <;> simp <;> linarith
  · intro p _
    have e1 : (c₂ + r * (p.1 - γ * c₂) - c₂) / r = p.1 - γ * c₂ := by
      rw [show c₂ + r * (p.1 - γ * c₂) - c₂ = r * (p.1 - γ * c₂) by ring]
      exact Int.mul_ediv_cancel_left _ hrZ
    have e2 : (v₂ + r * (p.2 - γ * v₂) - v₂) / r = p.2 - γ * v₂ := by
      rw [show v₂ + r * (p.2 - γ * v₂) - v₂ = r * (p.2 - γ * v₂) by ring]
      exact Int.mul_ediv_cancel_left _ hrZ
    simp only [e1, e2]
    ext <;> simp


/-! ## 2. A fibra de `contaA1` sobre `u` -/

open Classical in
/-- A fibra de `contaA1` sobre `u` (sem a condição em `u/A`). -/
noncomputable def fibraA1 (B₀ : ℝ) (S : ℕ) (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))
    (a₂ b₂ a₃ b₃ : ℝ) (u : ℕ) : ℕ :=
  ((Icc 1 ⌊16 * B₀⌋₊).filter (fun v : ℕ => Nat.Coprime u v ∧ a₂ ≤ (v : ℝ) / B₀ ∧
    (v : ℝ) / B₀ ≤ b₂ ∧ a₃ ≤ (cA (u, v) : ℝ) / u ∧ (cA (u, v) : ℝ) / u ≤ b₃ ∧
    congrA g₀ (u, v))).card

open Classical in
theorem contaA1_soma (A B₀ : ℝ) (S : ℕ) (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      ∑ u ∈ (Icc 1 ⌊16 * A⌋₊).filter (fun u : ℕ => a₁ ≤ (u : ℝ) / A ∧ (u : ℝ) / A ≤ b₁),
        fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u := by
  unfold contaA1 fibraA1
  rw [card_filter, sum_product, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with h
  · rw [card_filter]
    refine sum_congr rfl fun v _ => ?_
    simp only [h.1, h.2, true_and]
  · refine sum_eq_zero fun v _ => ?_
    rw [if_neg]
    intro h'
    exact h ⟨h'.2.1, h'.2.2.1⟩

section Fibra

variable {S : ℕ} [NeZero S] (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))

theorem zmod_eq_iff_modEq (x : ℤ) (z : ZMod S) : (x : ZMod S) = z ↔ x ≡ (z.val : ℤ) [ZMOD S] := by
  have : ((z.val : ℤ) : ZMod S) = z := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← ZMod.intCast_eq_intCast_iff, this]

theorem det_g0 :
    ((g₀ 0 0).val : ℤ) * (g₀ 1 1).val - (g₀ 0 1).val * (g₀ 1 0).val ≡ 1 [ZMOD S] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := Matrix.SpecialLinearGroup.det_coe g₀
  rw [Matrix.det_fin_two] at h
  push_cast
  simp only [ZMod.natCast_zmod_val]
  exact h

/-- Unicidade da completação normalizada. -/
theorem cA_unico {u v : ℕ} (hu : 1 ≤ u) {c : ℤ} (hc0 : 0 ≤ c) (hcu : c < u)
    (hdiv : (u : ℤ) ∣ 1 + c * v) : c = cA (u, v) := by
  have : NeZero u := ⟨by omega⟩
  obtain ⟨k, hk⟩ := hdiv
  have hcopZ : IsCoprime (v : ℤ) (u : ℤ) := ⟨-c, k, by linarith⟩
  have hcop : Nat.Coprime v u := Nat.isCoprime_iff_coprime.mp hcopZ
  have h1 : (c : ZMod u) * (v : ZMod u) = -1 := by
    have : ((1 + c * v : ℤ) : ZMod u) = 0 := by
      rw [hk]; push_cast; rw [ZMod.natCast_self, zero_mul]
    push_cast at this; linear_combination this
  have hinv : (v : ZMod u) * (v : ZMod u)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one v hcop
  have h2 : (c : ZMod u) = -((v : ZMod u)⁻¹) := by
    calc (c : ZMod u) = (c : ZMod u) * ((v : ZMod u) * (v : ZMod u)⁻¹) := by rw [hinv, mul_one]
      _ = ((c : ZMod u) * (v : ZMod u)) * (v : ZMod u)⁻¹ := by ring
      _ = -((v : ZMod u)⁻¹) := by rw [h1]; ring
  show c = ((-(((v : ℕ) : ZMod u)⁻¹)).val : ℤ)
  rw [← h2, ZMod.val_intCast, Int.emod_eq_of_lt hc0 hcu]

/-- Fatos sobre `S₁ = mdc(u, S)` e `S₂ = S/S₁`. -/
theorem fatos_S12 (hS : Squarefree S) (u : ℕ) :
    S = Nat.gcd u S * (S / Nat.gcd u S) ∧ Nat.Coprime (Nat.gcd u S) (S / Nat.gcd u S) ∧
      Nat.gcd u S ∣ u ∧ Nat.Coprime u (S / Nat.gcd u S) := by
  have hSS : S = Nat.gcd u S * (S / Nat.gcd u S) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right u S)).symm
  have hcop : Nat.Coprime (Nat.gcd u S) (S / Nat.gcd u S) := by
    have h := hS
    rw [hSS] at h
    exact (Nat.squarefree_mul_iff.mp h).1
  refine ⟨hSS, hcop, Nat.gcd_dvd_left u S, ?_⟩
  have h1 : Nat.gcd u (S / Nat.gcd u S) ∣ Nat.gcd u S :=
    Nat.gcd_dvd_gcd_of_dvd_right u (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right u S))
  have h2 : Nat.gcd u (S / Nat.gcd u S) ∣ S / Nat.gcd u S := Nat.gcd_dvd_right _ _
  have h3 := Nat.dvd_gcd h1 h2
  rw [hcop] at h3
  exact Nat.dvd_one.mp h3

/-- `c₀·v₀ ≡ −1 (mod S₁)` e `v₀` é invertível módulo `S₁`. -/
theorem v0_S1 {u : ℕ} (hu₀ : (u : ZMod S) = g₀ 0 0) :
    ((Nat.gcd u S : ℕ) : ℤ) ∣ -1 - ((g₀ 0 1).val : ℤ) * (g₀ 1 0).val ∧
      IsCoprime ((g₀ 1 0).val : ℤ) ((Nat.gcd u S : ℕ) : ℤ) := by
  have hdet := det_g0 g₀
  have huu₀ : (u : ℤ) ≡ (g₀ 0 0).val [ZMOD S] := (zmod_eq_iff_modEq _ _).mp (by simpa using hu₀)
  have hS1S : ((Nat.gcd u S : ℕ) : ℤ) ∣ S := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u S)
  have hS1u : ((Nat.gcd u S : ℕ) : ℤ) ∣ u := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u S)
  have ha : ((Nat.gcd u S : ℕ) : ℤ) ∣ 1 - (((g₀ 0 0).val : ℤ) * (g₀ 1 1).val -
      (g₀ 0 1).val * (g₀ 1 0).val) := hS1S.trans (Int.ModEq.dvd hdet)
  have hb : ((Nat.gcd u S : ℕ) : ℤ) ∣ ((g₀ 0 0).val : ℤ) := by
    have : ((Nat.gcd u S : ℕ) : ℤ) ∣ ((g₀ 0 0).val : ℤ) - u := hS1S.trans (Int.ModEq.dvd huu₀)
    have h' : ((g₀ 0 0).val : ℤ) = (((g₀ 0 0).val : ℤ) - u) + u := by ring
    rw [h']; exact dvd_add this hS1u
  have hd : ((Nat.gcd u S : ℕ) : ℤ) ∣ -1 - ((g₀ 0 1).val : ℤ) * (g₀ 1 0).val := by
    have h' : -1 - ((g₀ 0 1).val : ℤ) * (g₀ 1 0).val =
        -(1 - (((g₀ 0 0).val : ℤ) * (g₀ 1 1).val - (g₀ 0 1).val * (g₀ 1 0).val)) -
          ((g₀ 0 0).val : ℤ) * (g₀ 1 1).val := by ring
    rw [h']; exact dvd_sub (dvd_neg.mpr ha) (hb.mul_right _)
  refine ⟨hd, ?_⟩
  obtain ⟨t, ht⟩ := hd
  exact ⟨-((g₀ 0 1).val : ℤ), -t, by linarith⟩

/-- Ida: um `v` da fibra dá um par `(cA, v)` com as congruências. -/
theorem ida {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v) (hc : congrA g₀ (u, v)) :
    (cA (u, v) : ℤ) * v ≡ (u : ℤ) * (g₀ 1 1).val - 1 [ZMOD (u * S : ℕ)] ∧
    (cA (u, v) : ℤ) ≡ (g₀ 0 1).val [ZMOD S] ∧ (v : ℤ) ≡ (g₀ 1 0).val [ZMOD S] := by
  obtain ⟨_, h2, h3, h4⟩ := hc
  have h2' : (cA (u, v) : ℤ) ≡ (g₀ 0 1).val [ZMOD S] :=
    (zmod_eq_iff_modEq _ _).mp (by simpa using h2)
  have h3' : (v : ℤ) ≡ (g₀ 1 0).val [ZMOD S] := (zmod_eq_iff_modEq _ _).mp (by simpa using h3)
  have h4' : dA (u, v) ≡ (g₀ 1 1).val [ZMOD S] := (zmod_eq_iff_modEq _ _).mp h4
  refine ⟨?_, h2', h3'⟩
  have hdet := det_A (v := (u, v)) hu hcop
  simp only at hdet
  apply Int.modEq_iff_dvd.mpr
  have hd : (S : ℤ) ∣ (g₀ 1 1).val - dA (u, v) := Int.ModEq.dvd h4'
  have : (u : ℤ) * (g₀ 1 1).val - 1 - (cA (u, v) : ℤ) * v =
      u * (((g₀ 1 1).val : ℤ) - dA (u, v)) := by linarith
  rw [this]; push_cast; exact mul_dvd_mul_left _ hd

/-- Volta: um par com as congruências vem de um `v` da fibra. -/
theorem volta (hS : Squarefree S) {u : ℕ} (hu : 2 ≤ u) (hu₀ : (u : ZMod S) = g₀ 0 0) {v : ℕ}
    {c : ℤ} (hc0 : 0 ≤ c) (hcu : c ≤ u)
    (h1 : c * v ≡ (u : ℤ) * (g₀ 1 1).val - 1 [ZMOD (u * Nat.gcd u S : ℕ)])
    (h2 : c ≡ (g₀ 0 1).val [ZMOD (S / Nat.gcd u S : ℕ)])
    (h3 : (v : ℤ) ≡ (g₀ 1 0).val [ZMOD (S / Nat.gcd u S : ℕ)])
    (h4 : (v : ℤ) ≡ (g₀ 1 0).val [ZMOD (Nat.gcd u S : ℕ)]) :
    Nat.Coprime u v ∧ c = cA (u, v) ∧ congrA g₀ (u, v) := by
  obtain ⟨hSS, hcop12, hS1u, hcopu2⟩ := fatos_S12 hS u
  obtain ⟨hdet1, hv0cop⟩ := v0_S1 g₀ hu₀
  set S₁ := Nat.gcd u S with hS₁
  set S₂ := S / Nat.gcd u S with hS₂
  set c₀ : ℤ := ((g₀ 0 1).val : ℤ) with hc₀
  set v₀ : ℤ := ((g₀ 1 0).val : ℤ) with hv₀
  set d₀ : ℤ := ((g₀ 1 1).val : ℤ) with hd₀
  set u₀ : ℤ := ((g₀ 0 0).val : ℤ) with hu₀'
  have hdet : u₀ * d₀ - c₀ * v₀ ≡ 1 [ZMOD S] := det_g0 g₀
  have huu₀ : (u : ℤ) ≡ u₀ [ZMOD S] := (zmod_eq_iff_modEq _ _).mp (by simpa using hu₀)
  -- (a) u ∣ 1 + c v
  have hd1 : ((u * S₁ : ℕ) : ℤ) ∣ (u * d₀ - 1) - c * v := Int.ModEq.dvd h1
  have hdu : (u : ℤ) ∣ 1 + c * v := by
    have : (u : ℤ) ∣ (u * d₀ - 1) - c * v := dvd_trans ⟨S₁, by push_cast; ring⟩ hd1
    have h' : 1 + c * v = u * d₀ - ((u * d₀ - 1) - c * v) := by ring
    rw [h']; exact dvd_sub (dvd_mul_right _ _) this
  -- (b) coprimalidade
  obtain ⟨k, hk⟩ := hdu
  have hcopZ : IsCoprime (u : ℤ) (v : ℤ) := ⟨k, -c, by linarith⟩
  have hcop : Nat.Coprime u v := Nat.isCoprime_iff_coprime.mp hcopZ
  -- (c) c < u
  have hcu' : c < u := by
    rcases lt_or_eq_of_le hcu with h | h
    · exact h
    · exfalso
      rw [h] at hk
      have hd : (u : ℤ) ∣ 1 := ⟨k - v, by linarith⟩
      have := Int.eq_one_of_dvd_one (by positivity) hd
      omega
  -- (d) c = cA
  have hcA : c = cA (u, v) := cA_unico (by omega) hc0 hcu' ⟨k, hk⟩
  refine ⟨hcop, hcA, ?_⟩
  -- (e) congrA
  have hcopZ12 : ((S₁ : ℤ)).natAbs.Coprime ((S₂ : ℤ)).natAbs := by simpa using hcop12
  have hSZ : (S : ℤ) = (S₁ : ℤ) * S₂ := by exact_mod_cast hSS
  have crt : ∀ x y : ℤ, x ≡ y [ZMOD S₁] → x ≡ y [ZMOD S₂] → x ≡ y [ZMOD S] := by
    intro x y hx hy
    rw [hSZ]; exact (Int.modEq_and_modEq_iff_modEq_mul hcopZ12).mp ⟨hx, hy⟩
  have hS1S : (S₁ : ℤ) ∣ S := by rw [hSZ]; exact dvd_mul_right _ _
  have hS2S : (S₂ : ℤ) ∣ S := by rw [hSZ]; exact dvd_mul_left _ _
  have hS1u' : (S₁ : ℤ) ∣ u := Int.natCast_dvd_natCast.mpr hS1u
  -- c v ≡ -1 (mod S₁)
  have hcv1 : (S₁ : ℤ) ∣ -1 - c * v := by
    have : (S₁ : ℤ) ∣ (u * d₀ - 1) - c * v := dvd_trans ⟨u, by push_cast; ring⟩ hd1
    have h' : -1 - c * v = ((u * d₀ - 1) - c * v) - u * d₀ := by ring
    rw [h']; exact dvd_sub this (hS1u'.mul_right _)
  -- c ≡ c₀ (mod S₁)
  have hc1 : c ≡ c₀ [ZMOD S₁] := by
    apply Int.modEq_iff_dvd.mpr
    have hv : (S₁ : ℤ) ∣ v₀ - v := Int.ModEq.dvd h4
    have hprod : (S₁ : ℤ) ∣ (c₀ - c) * v₀ := by
      have h' : (c₀ - c) * v₀ = -(c * (v₀ - v)) + (-1 - c * v) - (-1 - c₀ * v₀) := by ring
      rw [h']; exact dvd_sub (dvd_add (dvd_neg.mpr (hv.mul_left _)) hcv1) hdet1
    exact (hv0cop.symm).dvd_of_dvd_mul_right hprod
  have hcS : c ≡ c₀ [ZMOD S] := crt c c₀ hc1 h2
  have hvS : (v : ℤ) ≡ v₀ [ZMOD S] := crt v v₀ h4 h3
  -- dA ≡ d₀ (mod S)
  have hdetA := det_A (v := (u, v)) (by omega) hcop
  simp only at hdetA
  rw [← hcA] at hdetA
  have hdS1 : dA (u, v) ≡ d₀ [ZMOD S₁] := by
    apply Int.modEq_iff_dvd.mpr
    have h' : ((u * S₁ : ℕ) : ℤ) ∣ (u : ℤ) * (d₀ - dA (u, v)) := by
      have : (u : ℤ) * (d₀ - dA (u, v)) = (u * d₀ - 1) - c * v := by linarith
      rw [this]; exact hd1
    push_cast at h'
    exact Int.dvd_of_mul_dvd_mul_left (by positivity) h'
  have hdS2 : dA (u, v) ≡ d₀ [ZMOD S₂] := by
    apply Int.modEq_iff_dvd.mpr
    have hu2 : (S₂ : ℤ) ∣ u₀ - u := hS2S.trans (Int.ModEq.dvd huu₀)
    have hdt : (S₂ : ℤ) ∣ 1 - (u₀ * d₀ - c₀ * v₀) := hS2S.trans (Int.ModEq.dvd hdet)
    have hv2 : (S₂ : ℤ) ∣ v₀ - v := Int.ModEq.dvd h3
    have hc2 : (S₂ : ℤ) ∣ c₀ - c := Int.ModEq.dvd h2
    have hprod : (S₂ : ℤ) ∣ (u : ℤ) * (d₀ - dA (u, v)) := by
      have h' : (u : ℤ) * (d₀ - dA (u, v)) =
          -((u₀ - u) * d₀) - (1 - (u₀ * d₀ - c₀ * v₀)) + c₀ * (v₀ - v) + (c₀ - c) * v := by
        linarith
      rw [h']
      exact dvd_add (dvd_add (dvd_sub (dvd_neg.mpr (hu2.mul_right _)) hdt) (hv2.mul_left _))
        (hc2.mul_right _)
    have hcop2 : IsCoprime (S₂ : ℤ) (u : ℤ) := Nat.isCoprime_iff_coprime.mpr hcopu2.symm
    exact hcop2.dvd_of_dvd_mul_left hprod
  have hdS : dA (u, v) ≡ d₀ [ZMOD S] := crt _ _ hdS1 hdS2
  refine ⟨hu₀, ?_, ?_, ?_⟩
  · have := (zmod_eq_iff_modEq ((cA (u, v) : ℕ) : ℤ) (g₀ 0 1)).mpr (by rw [← hcA]; exact hcS)
    simpa using this
  · have := (zmod_eq_iff_modEq ((v : ℕ) : ℤ) (g₀ 1 0)).mpr hvS
    simpa using this
  · exact (zmod_eq_iff_modEq _ _).mpr hdS

/-- **A fibra sobre `u` como contagem de pares `(c, v)`**. -/
theorem fibra_pares (hS : Squarefree S) {u : ℕ} (hu : 2 ≤ u) (hu₀ : (u : ZMod S) = g₀ 0 0)
    {B₀ a₂ b₂ a₃ b₃ : ℝ} (hB : 0 < B₀) (ha₂ : 1 ≤ a₂) (hb₂ : b₂ ≤ 16) (ha₃ : 0 ≤ a₃)
    (hb₃ : b₃ ≤ 1) :
    fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u =
      ((Icc ⌈a₃ * u⌉ ⌊b₃ * u⌋ ×ˢ Icc ⌈a₂ * B₀⌉ ⌊b₂ * B₀⌋).filter fun p : ℤ × ℤ =>
        p.1 * p.2 ≡ (u : ℤ) * (g₀ 1 1).val - 1 [ZMOD (u * Nat.gcd u S : ℕ)] ∧
        p.1 ≡ (g₀ 0 1).val [ZMOD (S / Nat.gcd u S : ℕ)] ∧
        p.2 ≡ (g₀ 1 0).val [ZMOD (S / Nat.gcd u S : ℕ)] ∧
        p.2 ≡ (g₀ 1 0).val [ZMOD (Nat.gcd u S : ℕ)]).card := by
  unfold fibraA1
  have hu0 : (0 : ℝ) < u := by positivity
  have hSdiv : S = Nat.gcd u S * (S / Nat.gcd u S) := (fatos_S12 hS u).1
  refine card_nbij' (fun v => ((cA (u, v) : ℤ), (v : ℤ))) (fun p => p.2.toNat) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at hv
    obtain ⟨⟨hv1, hv16⟩, hcop, h2a, h2b, h3a, h3b, hcg⟩ := hv
    obtain ⟨i1, i2, i3⟩ := ida g₀ (by omega) hcop hcg
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [Int.ceil_le]; push_cast; rw [le_div_iff₀ hu0] at h3a; linarith
    · rw [Int.le_floor]; push_cast; rw [div_le_iff₀ hu0] at h3b; linarith
    · rw [Int.ceil_le]; push_cast; rw [le_div_iff₀ hB] at h2a; linarith
    · rw [Int.le_floor]; push_cast; rw [div_le_iff₀ hB] at h2b; linarith
    · refine i1.of_dvd ?_
      push_cast
      exact mul_dvd_mul_left _ (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u S))
    · exact i2.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right u S)))
    · exact i3.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right u S)))
    · exact i3.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u S))
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨hc1, hc2⟩, hv1, hv2⟩, h1, h2, h3, h4⟩ := hp
    have hcR1 : a₃ * u ≤ (p.1 : ℝ) := Int.ceil_le.mp hc1
    have hcR2 : (p.1 : ℝ) ≤ b₃ * u := Int.le_floor.mp hc2
    have hvR1 : a₂ * B₀ ≤ (p.2 : ℝ) := Int.ceil_le.mp hv1
    have hvR2 : (p.2 : ℝ) ≤ b₂ * B₀ := Int.le_floor.mp hv2
    have hp2pos : (0 : ℝ) < p.2 := by nlinarith
    have hp2 : 0 ≤ p.2 := by exact_mod_cast hp2pos.le
    have hp1 : 0 ≤ p.1 := by
      have : (0 : ℝ) ≤ p.1 := by nlinarith
      exact_mod_cast this
    have hp1u : p.1 ≤ u := by
      have : (p.1 : ℝ) ≤ u := by nlinarith
      exact_mod_cast this
    have ht : ((p.2.toNat : ℕ) : ℤ) = p.2 := Int.toNat_of_nonneg hp2
    rw [← ht] at h1 h3 h4
    obtain ⟨hcop, hcA, hcg⟩ := volta g₀ hS hu hu₀ hp1 hp1u h1 h2 h3 h4
    simp only [coe_filter, Set.mem_setOf_eq, mem_Icc]
    have htR : ((p.2.toNat : ℕ) : ℝ) = p.2 := by exact_mod_cast ht
    have hcAR : ((cA (u, p.2.toNat) : ℕ) : ℝ) = (p.1 : ℝ) := by exact_mod_cast hcA.symm
    refine ⟨⟨?_, ?_⟩, hcop, ?_, ?_, ?_, ?_, hcg⟩
    · have : (0 : ℤ) < p.2 := by exact_mod_cast hp2pos
      omega
    · apply Nat.le_floor; rw [htR]; nlinarith
    · rw [htR, le_div_iff₀ hB]; linarith
    · rw [htR, div_le_iff₀ hB]; linarith
    · rw [hcAR, le_div_iff₀ hu0]; linarith
    · rw [hcAR, div_le_iff₀ hu0]; linarith
  · intro v _
    simp
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨hc1, hc2⟩, hv1, hv2⟩, h1, h2, h3, h4⟩ := hp
    have hcR1 : a₃ * u ≤ (p.1 : ℝ) := Int.ceil_le.mp hc1
    have hcR2 : (p.1 : ℝ) ≤ b₃ * u := Int.le_floor.mp hc2
    have hvR1 : a₂ * B₀ ≤ (p.2 : ℝ) := Int.ceil_le.mp hv1
    have hp2pos : (0 : ℝ) < p.2 := by nlinarith
    have hp2 : 0 ≤ p.2 := by exact_mod_cast hp2pos.le
    have hp1 : 0 ≤ p.1 := by
      have : (0 : ℝ) ≤ p.1 := by nlinarith
      exact_mod_cast this
    have hp1u : p.1 ≤ u := by
      have : (p.1 : ℝ) ≤ u := by nlinarith
      exact_mod_cast this
    have ht : ((p.2.toNat : ℕ) : ℤ) = p.2 := Int.toNat_of_nonneg hp2
    rw [← ht] at h1 h3 h4
    obtain ⟨_, hcA, _⟩ := volta g₀ hS hu hu₀ hp1 hp1u h1 h2 h3 h4
    exact Prod.ext hcA.symm ht

end Fibra


/-! ## 3. A cota para cada `u` -/

/-- **Cota da fibra sobre `u`**: a fibra é uma contagem torcida na hipérbole módulo `u·S₁`. -/
theorem fibra_cota {S : ℕ} [NeZero S] (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))
    (hS : Squarefree S) {u : ℕ} (hu : 2 ≤ u) (hu₀ : (u : ZMod S) = g₀ 0 0)
    {B₀ a₂ b₂ a₃ b₃ : ℝ} (hB : 0 < B₀) (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 16)
    (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1) :
    ∃ y : ℤ, Int.gcd y (Nat.gcd u S) = 1 ∧
      |(fibraA1 B₀ S g₀ a₂ b₂ a₃ b₃ u : ℝ) -
        (nUnid (u * Nat.gcd u S) (Nat.gcd u S) y : ℝ) / ((u * Nat.gcd u S : ℕ) : ℝ) ^ 2 *
          ((b₃ - a₃) * u / (S / Nat.gcd u S : ℕ)) * ((b₂ - a₂) * B₀ / (S / Nat.gcd u S : ℕ))| ≤
      Etorc (u * Nat.gcd u S) (Nat.gcd u S) ((b₂ - a₂) * B₀ / (S / Nat.gcd u S : ℕ)) := by
  obtain ⟨hSS, hcop12, hS1u, hcopu2⟩ := fatos_S12 hS u
  obtain ⟨_, hv0cop⟩ := v0_S1 g₀ hu₀
  have hSpos : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hS1pos : 1 ≤ Nat.gcd u S := Nat.gcd_pos_of_pos_left _ (by omega)
  have hS2pos : 1 ≤ S / Nat.gcd u S := by
    rcases Nat.eq_zero_or_pos (S / Nat.gcd u S) with h | h
    · rw [h, mul_zero] at hSS; omega
    · exact h
  have hm1 : 1 ≤ u * Nat.gcd u S := by nlinarith
  have hS1m : Nat.gcd u S ∣ u * Nat.gcd u S := Dvd.intro_left u rfl
  have hcop2m : Nat.Coprime (S / Nat.gcd u S) (u * Nat.gcd u S) :=
    Nat.Coprime.mul_right hcopu2.symm hcop12.symm
  have hgcd : Int.gcd ((S / Nat.gcd u S : ℕ) : ℤ) ((u * Nat.gcd u S : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop2m
  set γ : ℤ := Int.gcdA ((S / Nat.gcd u S : ℕ) : ℤ) ((u * Nat.gcd u S : ℕ) : ℤ) with hγdef
  set γ' : ℤ := Int.gcdB ((S / Nat.gcd u S : ℕ) : ℤ) ((u * Nat.gcd u S : ℕ) : ℤ) with hγ'def
  have hb := Int.gcd_eq_gcd_ab ((S / Nat.gcd u S : ℕ) : ℤ) ((u * Nat.gcd u S : ℕ) : ℤ)
  rw [hgcd] at hb
  rw [← hγdef, ← hγ'def] at hb
  have hγ : ((S / Nat.gcd u S : ℕ) : ℤ) * γ ≡ 1 [ZMOD (u * Nat.gcd u S : ℕ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨γ', by push_cast at hb ⊢; linarith⟩
  have hγcop : IsCoprime γ ((u * Nat.gcd u S : ℕ) : ℤ) :=
    ⟨((S / Nat.gcd u S : ℕ) : ℤ), γ', by push_cast at hb ⊢; linarith⟩
  set c₀ : ℤ := ((g₀ 0 1).val : ℤ) with hc₀
  set v₀ : ℤ := ((g₀ 1 0).val : ℤ) with hv₀
  set w : ℤ := (u : ℤ) * (g₀ 1 1).val - 1 with hw
  have key := mudanca (q := u * Nat.gcd u S) (r := S / Nat.gcd u S) (s := Nat.gcd u S)
    hS2pos hS1m hγ c₀ v₀ v₀ w (a₃ * u) (b₃ * u) (a₂ * B₀) (b₂ * B₀)
  rw [fibra_pares g₀ hS hu hu₀ hB ha₂ hb₂ ha₃ hb₃, key]
  -- coprimalidades
  have hwcop : IsCoprime w ((u * Nat.gcd u S : ℕ) : ℤ) := by
    obtain ⟨t, ht⟩ := hS1u
    push_cast
    refine IsCoprime.mul_right ⟨-1, (g₀ 1 1).val, by rw [hw]; ring⟩ ?_
    refine ⟨-1, (t : ℤ) * (g₀ 1 1).val, ?_⟩
    rw [hw]
    have : (u : ℤ) = (Nat.gcd u S : ℤ) * t := by exact_mod_cast ht
    rw [this]; ring
  have hw' : Int.gcd (γ ^ 2 * w) ((u * Nat.gcd u S : ℕ) : ℤ) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left (hγcop.pow_left) hwcop)
  have hy : Int.gcd (γ * v₀) ((Nat.gcd u S : ℕ) : ℤ) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    refine IsCoprime.mul_left ?_ hv0cop
    exact hγcop.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hS1m)
  refine ⟨γ * v₀, hy, ?_⟩
  have hS2R : (0 : ℝ) < ((S / Nat.gcd u S : ℕ) : ℝ) := by exact_mod_cast hS2pos
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have h1 : (a₃ * u - c₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * c₀ ≤
      (b₃ * u - c₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * c₀ := by
    have : a₃ * (u : ℝ) ≤ b₃ * u := mul_le_mul_of_nonneg_right hab₃ hu0
    have := div_le_div_of_nonneg_right (by linarith : a₃ * (u : ℝ) - c₀ ≤ b₃ * u - c₀) hS2R.le
    linarith
  have h2 : (a₂ * B₀ - v₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * v₀ ≤
      (b₂ * B₀ - v₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * v₀ := by
    have : a₂ * B₀ ≤ b₂ * B₀ := mul_le_mul_of_nonneg_right hab₂ hB.le
    have := div_le_div_of_nonneg_right (by linarith : a₂ * B₀ - v₀ ≤ b₂ * B₀ - v₀) hS2R.le
    linarith
  have e1 : ((b₃ * u - c₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * c₀) -
      ((a₃ * u - c₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * c₀) =
      (b₃ - a₃) * u / ((S / Nat.gcd u S : ℕ) : ℝ) := by ring
  have e2 : ((b₂ * B₀ - v₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * v₀) -
      ((a₂ * B₀ - v₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * v₀) =
      (b₂ - a₂) * B₀ / ((S / Nat.gcd u S : ℕ) : ℝ) := by ring
  have hl1 : ((b₃ * u - c₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * c₀) -
      ((a₃ * u - c₀) / ((S / Nat.gcd u S : ℕ) : ℝ) + γ * c₀) ≤ ((u * Nat.gcd u S : ℕ) : ℝ) := by
    rw [e1]
    have hS2R1 : (1 : ℝ) ≤ ((S / Nat.gcd u S : ℕ) : ℝ) := by exact_mod_cast hS2pos
    have hS1R1 : (1 : ℝ) ≤ ((Nat.gcd u S : ℕ) : ℝ) := by exact_mod_cast hS1pos
    have hba : b₃ - a₃ ≤ 1 := by linarith
    calc (b₃ - a₃) * u / ((S / Nat.gcd u S : ℕ) : ℝ) ≤ (b₃ - a₃) * u := by
          apply div_le_self (by nlinarith) hS2R1
      _ ≤ 1 * u := by nlinarith
      _ ≤ ((u * Nat.gcd u S : ℕ) : ℝ) := by push_cast; nlinarith
  have hc := hipTorc_cota (y₀ := γ * v₀) hm1 hS1pos hS1m hw' h1 h2 hl1
  rw [e1, e2] at hc
  exact hc

end H1Lichtman

#print axioms H1Lichtman.mudanca
#print axioms H1Lichtman.contaA1_soma
#print axioms H1Lichtman.fibra_pares
#print axioms H1Lichtman.fibra_cota
