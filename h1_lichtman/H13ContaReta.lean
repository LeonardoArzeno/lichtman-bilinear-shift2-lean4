/-
# Pontos de um bloco do reticulado numa reta módulo p   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Lichtman (11.14) com Lü–Wang–Wu (4.49): quando um primo p
  volta da memória, a reta guardada impõe uma congruência linear módulo p ao alvo; como p ∤ d, ela é não
  trivial nas coordenadas da caixa do reticulado, e o número de alvos cai para ≈ Y/p + Y^{0,8}.

DEFINIÇÕES
  coefA p ℓ, coefB p ℓ = (1, 0) se ℓ = p (a reta x ≡ 0), senão (−ℓ, 1) (a reta y ≡ ℓx).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `caixa_reduzida2` : `caixa_reduzida` com a base reduzida (k₀, k₂), det(k₀, k₂) = 1, explícita.
  * `conta_congruencia2` : #{k ∈ [−A,A]×[−B,B] : p | a₀k₁ + b₀k₂} ≤ (2A+1)(2B+1)/p + (2A+1) + (2B+1),
    se p não divide os dois coeficientes.
  * `coef_nao_dvd`, `linP_cong` : linP p v = ℓ ⟹ p | coefA·x + coefB·y, com (coefA, coefB) ≢ 0 mod p.
  * `conta_reta` : para posições com d | det(v₀, v), |det(v₀, v)| ≤ c·d·Y, x ≤ 16x₀ (c ≥ 16), v₀ primitivo
    e bom com d, p primo com p ∤ d, e (a₀, b₀) ≢ 0 mod p:
        #{v : p | a₀x + b₀y} ≤ (48c²Y + 8cY^{1/2} + 6cY^{0,8} + 1)/p + (6cY^{0,8} + 1) + (4cY^{1/2} + 1).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * v₀ bom: primeiro teste (9.15); p ∤ d: o primo que volta não está ativo (consistência da memória).
-/
import H13Ligadas
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. A caixa reduzida com a base explícita -/

theorem caixa_reduzida2 {Y α c : ℝ} (hY : 1 ≤ Y)
    (hdio : ∀ k : ℤ, 1 ≤ k → (k : ℝ) ≤ Y ^ (0.2 : ℝ) → ∀ j : ℤ, Y ^ (-(0.7 : ℝ)) < |k * α - j|) :
    ∃ lam : ℝ, Y ^ (-(0.8 : ℝ)) ≤ lam ∧ lam ≤ Y ^ (-(1 / 2 : ℝ)) ∧
      ∃ k₀ k₂ : ℤ × ℤ, detZ k₀ k₂ = 1 ∧
        ∀ k, normaM (vetL Y α k) ≤ c →
          (detZ k k₂, detZ k₀ k) ∈ intervaloZ ⌊3 * c / lam⌋₊ ×ˢ intervaloZ ⌊2 * c * Y * lam⌋₊ := by
  have hY0 : 0 < Y := by linarith
  obtain ⟨k₀, hk₀, hle, hmin⟩ := existe_minimo hY α
  have hlo : Y ^ (-(0.8 : ℝ)) ≤ normaM (vetL Y α k₀) := curto_grande hY hdio hk₀
  have hlam0 : 0 < normaM (vetL Y α k₀) := lt_of_lt_of_le (Real.rpow_pos_of_pos hY0 _) hlo
  have hg := minimo_primitivo hk₀ hlam0 hmin
  obtain ⟨k₂, hk₂⟩ := completa_base hg
  have hlam2 : normaM (vetL Y α k₀) ^ 2 ≤ 1 / Y := by
    have h1 : normaM (vetL Y α k₀) ^ 2 ≤ (Y ^ (-(1 / 2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlam0.le hle 2
    have h2 : (Y ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
      rw [Real.rpow_neg_one]
    linarith
  obtain ⟨k₂', hdet, hnorm⟩ := base_reduzida hY0 hk₂ rfl hlam0 hlam2
  refine ⟨normaM (vetL Y α k₀), hlo, hle, k₀, k₂', hdet, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := coordenadas_caixa hY0 rfl hlam0 hnorm hk
  exact Finset.mem_product.mpr ⟨mem_intervaloZ_de_abs (by push_cast at h1 ⊢; exact h1),
    mem_intervaloZ_de_abs (by push_cast at h2 ⊢; exact h2)⟩

/-- `conta_congruencia` simétrica: basta um coeficiente invertível módulo `p`. -/
theorem conta_congruencia2 (A B : ℕ) {p : ℕ} (hp : p.Prime) {a₀ b₀ : ℤ}
    (hab : ¬ ((p : ℤ) ∣ a₀ ∧ (p : ℤ) ∣ b₀)) :
    (((intervaloZ A ×ˢ intervaloZ B).filter
        (fun k : ℤ × ℤ => (p : ℤ) ∣ a₀ * k.1 + b₀ * k.2)).card : ℝ) ≤
      ((2 * A + 1 : ℕ) : ℝ) * ((2 * B + 1 : ℕ) : ℝ) / p + ((2 * A + 1 : ℕ) : ℝ) +
        ((2 * B + 1 : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hb : (p : ℤ) ∣ b₀
  · have ha : ¬ (p : ℤ) ∣ a₀ := fun h => hab ⟨h, hb⟩
    -- troca as coordenadas
    have h := conta_congruencia B A hp (a₀ := b₀) (b₀ := a₀) ha
    have hbij : ((intervaloZ A ×ˢ intervaloZ B).filter
        (fun k : ℤ × ℤ => (p : ℤ) ∣ a₀ * k.1 + b₀ * k.2)).card =
        ((intervaloZ B ×ˢ intervaloZ A).filter
        (fun k : ℤ × ℤ => (p : ℤ) ∣ b₀ * k.1 + a₀ * k.2)).card := by
      apply Finset.card_bij (fun k _ => (k.2, k.1))
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_product] at hk ⊢
        exact ⟨⟨hk.1.2, hk.1.1⟩, by rw [add_comm]; exact hk.2⟩
      · intro k _ k' _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro k hk
        refine ⟨(k.2, k.1), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product] at hk ⊢
        exact ⟨⟨hk.1.2, hk.1.1⟩, by rw [add_comm]; exact hk.2⟩
    rw [hbij]
    refine h.trans ?_
    have e : ((2 * B + 1 : ℕ) : ℝ) * (((2 * A + 1 : ℕ) : ℝ) / p + 1) =
        ((2 * A + 1 : ℕ) : ℝ) * ((2 * B + 1 : ℕ) : ℝ) / p + ((2 * B + 1 : ℕ) : ℝ) := by
      field_simp; try ring
    rw [e]
    have : (0 : ℝ) ≤ ((2 * A + 1 : ℕ) : ℝ) := by positivity
    linarith
  · have h := conta_congruencia A B hp (a₀ := a₀) hb
    refine h.trans ?_
    have e : ((2 * A + 1 : ℕ) : ℝ) * (((2 * B + 1 : ℕ) : ℝ) / p + 1) =
        ((2 * A + 1 : ℕ) : ℝ) * ((2 * B + 1 : ℕ) : ℝ) / p + ((2 * A + 1 : ℕ) : ℝ) := by
      field_simp; try ring
    rw [e]
    have : (0 : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) := by positivity
    linarith


/-! ## 2. A reta módulo `p` como congruência linear -/

/-- Os coeficientes da reta `ℓ` módulo `p`: `x ≡ 0` se `ℓ = p`, senão `y − ℓx ≡ 0`. -/
def coefA (p ℓ : ℕ) : ℤ := if ℓ = p then 1 else -(ℓ : ℤ)
def coefB (p ℓ : ℕ) : ℤ := if ℓ = p then 0 else 1

theorem coef_nao_dvd {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    ¬ ((p : ℤ) ∣ coefA p ℓ ∧ (p : ℤ) ∣ coefB p ℓ) := by
  unfold coefA coefB
  rintro ⟨h1, h2⟩
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    rw [Int.natCast_dvd_ofNat]; exact hp.not_dvd_one
  split_ifs at h1 h2
  · exact hp1 h1
  · exact hp1 h2

theorem linP_cong {p : ℕ} (hp : p.Prime) {v : ℕ × ℕ} (hv : ¬ ((p : ℤ) ∣ v.1 ∧ (p : ℤ) ∣ v.2))
    {ℓ : ℕ} (h : linP p v = ℓ) : (p : ℤ) ∣ coefA p ℓ * v.1 + coefB p ℓ * v.2 := by
  haveI := Fact.mk hp
  unfold linP at h
  split_ifs at h with hx
  · subst h
    unfold coefA coefB
    simp only [↓reduceIte, one_mul, zero_mul, add_zero]
    exact hx
  · have hℓlt : ℓ < p := by rw [← h]; exact ZMod.val_lt _
    have hne : ℓ ≠ p := hℓlt.ne
    unfold coefA coefB
    rw [if_neg hne, if_neg hne]
    have hz : ((ℓ : ℕ) : ZMod p) = (v.2 : ZMod p) * (v.1 : ZMod p)⁻¹ := by
      rw [← h, ZMod.natCast_zmod_val]
    have hx' : (v.1 : ZMod p) ≠ 0 := by
      intro h0
      apply hx
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hz]
    field_simp
    ring

/-! ## 3. A contagem numa reta dentro de um bloco -/

/-- **Pontos de um bloco numa congruência linear módulo p** (LWW (4.49)): para posições com o
mesmo padrão de retas que `v₀` (bom com `d`), perto de `v₀`, e `p ∤ d`, a congruência
`p | a₀x + b₀y` com `(a₀, b₀) ≢ 0` tem no máximo `≈ Y/p + Y^{0,8}` soluções. -/
theorem conta_reta {Y : ℝ} (hY : 1 ≤ Y) {d : ℕ} (hd : 0 < d) {v₀ : ℕ × ℕ} (hx0 : 1 ≤ v₀.1)
    (hcop0 : Nat.Coprime v₀.1 v₀.2)
    (hdio : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Y ^ (1 / 5 : ℝ) → ∀ k : ℤ,
      Y ^ (-(7 / 10 : ℝ)) < |(m : ℝ) * d * rV v₀ - k|)
    {c : ℝ} (hc : 16 ≤ c) (T : Finset (ℕ × ℕ))
    (hT : ∀ v ∈ T, (d : ℤ) ∣ detN v₀ v ∧ |(detN v₀ v : ℝ)| ≤ c * d * Y ∧ (v.1 : ℝ) ≤ 16 * v₀.1)
    {p : ℕ} (hp : p.Prime) (hpd : ¬ (p : ℤ) ∣ d) {a₀ b₀ : ℤ}
    (hab : ¬ ((p : ℤ) ∣ a₀ ∧ (p : ℤ) ∣ b₀)) :
    ((T.filter (fun v => (p : ℤ) ∣ a₀ * v.1 + b₀ * v.2)).card : ℝ) ≤
      (48 * c ^ 2 * Y + 8 * c * Y ^ (1 / 2 : ℝ) + 6 * c * Y ^ (0.8 : ℝ) + 1) / p +
        (6 * c * Y ^ (0.8 : ℝ) + 1) + (4 * c * Y ^ (1 / 2 : ℝ) + 1) := by
  classical
  have hY0 : 0 < Y := by linarith
  have hd0r : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdio' : ∀ k : ℤ, 1 ≤ k → (k : ℝ) ≤ Y ^ (0.2 : ℝ) → ∀ j : ℤ,
      Y ^ (-(0.7 : ℝ)) < |k * alfaB v₀ d - j| := by
    intro k hk hkY j
    have hkn : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hm := hdio k.toNat (by omega) (by
      rw [hkn, show (1 / 5 : ℝ) = (0.2 : ℝ) by norm_num]; exact hkY) (-j)
    rw [hkn, show (-(7 / 10 : ℝ)) = (-(0.7 : ℝ)) by norm_num] at hm
    unfold alfaB
    have e : (k : ℝ) * (-(d : ℝ) * rV v₀) - j = -((k : ℝ) * d * rV v₀ - ((-j : ℤ) : ℝ)) := by
      push_cast; ring
    rw [e, abs_neg]; exact hm
  obtain ⟨lam, hl1, hl2, k₀, k₂, hdet, hbox⟩ := caixa_reduzida2 (c := c) hY hdio'
  set K : ℕ × ℕ → ℤ × ℤ := fun v =>
    (detZ (coordB v₀ d v) k₂, detZ k₀ (coordB v₀ d v)) with hK
  -- K leva T à caixa
  have hKR : ∀ v ∈ T, K v ∈ intervaloZ ⌊3 * c / lam⌋₊ ×ˢ intervaloZ ⌊2 * c * Y * lam⌋₊ := by
    intro v hv
    obtain ⟨hdv, hdet', hx⟩ := hT v hv
    apply hbox
    rw [vetL_coordB hx0 hcop0 hd hdv]
    unfold normaM
    apply max_le
    · rw [abs_div, abs_div, abs_of_pos hY0, abs_of_pos hd0r, div_div, div_le_iff₀ (by positivity)]
      exact le_of_le_of_eq hdet' (by ring)
    · have hx0r : (0 : ℝ) < v₀.1 := by exact_mod_cast hx0
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hx0r]
      exact hx.trans (mul_le_mul_of_nonneg_right hc hx0r.le)
  -- K é injetiva em T
  have hKinj : Set.InjOn K ↑T := by
    intro v hv v' hv' h
    have h1 : detZ (coordB v₀ d v) k₂ = detZ (coordB v₀ d v') k₂ := congrArg Prod.fst h
    have h2 : detZ k₀ (coordB v₀ d v) = detZ k₀ (coordB v₀ d v') := congrArg Prod.snd h
    have hc' : coordB v₀ d v = coordB v₀ d v' := by
      rw [decomp_cramer hdet (coordB v₀ d v), decomp_cramer hdet (coordB v₀ d v'), h1, h2]
    apply zv_inj
    rw [decomp_coordB hx0 hcop0 v, decomp_coordB hx0 hcop0 v']
    have g1 : detZ (zv v) (wstar v₀) = detZ (zv v') (wstar v₀) := congrArg Prod.fst hc'
    have g2 : detN v₀ v / d = detN v₀ v' / d := congrArg Prod.snd hc'
    have g3 : detN v₀ v = detN v₀ v' := by
      obtain ⟨m, hm⟩ := (hT v hv).1
      obtain ⟨m', hm'⟩ := (hT v' hv').1
      rw [hm, hm', Int.mul_ediv_cancel_left _ hd0, Int.mul_ediv_cancel_left _ hd0] at g2
      rw [hm, hm', g2]
    rw [g1, g3]
  -- a congruência nas coordenadas da caixa
  set F₀ : ℤ := a₀ * v₀.1 + b₀ * v₀.2 with hF₀
  set G₀ : ℤ := a₀ * (wstar v₀).1 + b₀ * (wstar v₀).2 with hG₀
  set α' : ℤ := k₀.1 * F₀ + d * k₀.2 * G₀ with hα'
  set β' : ℤ := k₂.1 * F₀ + d * k₂.2 * G₀ with hβ'
  have hlin : ∀ v ∈ T, a₀ * v.1 + b₀ * v.2 = α' * (K v).1 + β' * (K v).2 := by
    intro v hv
    obtain ⟨m, hm⟩ := (hT v hv).1
    have e1 := decomp_coordB hx0 hcop0 v
    have e2 := decomp_cramer hdet (coordB v₀ d v)
    have ex : (v.1 : ℤ) = detN v₀ v * (wstar v₀).1 + detZ (zv v) (wstar v₀) * v₀.1 := by
      have := congrArg Prod.fst e1
      simp only [zv, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
      exact this
    have ey : (v.2 : ℤ) = detN v₀ v * (wstar v₀).2 + detZ (zv v) (wstar v₀) * v₀.2 := by
      have := congrArg Prod.snd e1
      simp only [zv, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
      exact this
    have eh : detZ (zv v) (wstar v₀) = detZ k₀ (coordB v₀ d v) * k₂.1 +
        detZ (coordB v₀ d v) k₂ * k₀.1 := by
      have := congrArg Prod.fst e2
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
      unfold coordB at this ⊢
      exact this
    have el : detN v₀ v / d = detZ k₀ (coordB v₀ d v) * k₂.2 + detZ (coordB v₀ d v) k₂ * k₀.2 := by
      have := congrArg Prod.snd e2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
      unfold coordB at this ⊢
      exact this
    have eD : detN v₀ v = d * (detN v₀ v / d) := by
      rw [hm, Int.mul_ediv_cancel_left _ hd0]
    simp only [hK]
    rw [ex, ey, eD, el, eh]
    rw [hα', hβ', hF₀, hG₀]
    ring
  have hnz : ¬ ((p : ℤ) ∣ α' ∧ (p : ℤ) ∣ β') := by
    rintro ⟨h1, h2⟩
    have hF : (p : ℤ) ∣ F₀ := by
      have e : F₀ = k₂.2 * α' - k₀.2 * β' := by
        rw [hα', hβ']; unfold detZ at hdet; linear_combination (-F₀) * hdet
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    have hG : (p : ℤ) ∣ d * G₀ := by
      have e : d * G₀ = k₀.1 * β' - k₂.1 * α' := by
        rw [hα', hβ']; unfold detZ at hdet; linear_combination (-(d * G₀)) * hdet
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hG' : (p : ℤ) ∣ G₀ := (hpp.dvd_or_dvd hG).resolve_left hpd
    have hw := det_wstar hx0 hcop0
    unfold detZ zv at hw
    simp only at hw
    apply hab
    constructor
    · have e : a₀ = (wstar v₀).2 * F₀ - (v₀.2 : ℤ) * G₀ := by
        rw [hF₀, hG₀]; linear_combination (-a₀) * hw
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right hG' _)
    · have e : b₀ = (v₀.1 : ℤ) * G₀ - (wstar v₀).1 * F₀ := by
        rw [hF₀, hG₀]; linear_combination (-b₀) * hw
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hG' _) (dvd_mul_of_dvd_right hF _)
  -- a contagem
  have hcard : (T.filter (fun v => (p : ℤ) ∣ a₀ * v.1 + b₀ * v.2)).card ≤
      ((intervaloZ ⌊3 * c / lam⌋₊ ×ˢ intervaloZ ⌊2 * c * Y * lam⌋₊).filter
        (fun k : ℤ × ℤ => (p : ℤ) ∣ α' * k.1 + β' * k.2)).card := by
    apply Finset.card_le_card_of_injOn K
    · intro v hv
      obtain ⟨hvT, hvp⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨hKR v hvT, ?_⟩
      rw [← hlin v hvT]; exact hvp
    · intro v hv v' hv' h
      exact hKinj (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv').1 h
  have hcc := conta_congruencia2 ⌊3 * c / lam⌋₊ ⌊2 * c * Y * lam⌋₊ hp hnz
  -- as dimensões da caixa
  have hlam0 : 0 < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos hY0 _) hl1
  have hl1' : 1 / lam ≤ Y ^ (0.8 : ℝ) := by
    rw [div_le_iff₀ hlam0]
    have h := mul_le_mul_of_nonneg_left hl1 (Real.rpow_nonneg hY0.le (0.8 : ℝ))
    rw [← Real.rpow_add hY0] at h
    norm_num at h
    linarith
  have hYl : Y * lam ≤ Y ^ (1 / 2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hl2 hY0.le
    have e : Y * Y ^ (-(1 / 2 : ℝ)) = Y ^ (1 / 2 : ℝ) := by
      rw [show Y * Y ^ (-(1 / 2 : ℝ)) = Y ^ (1 : ℝ) * Y ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hY0]
      norm_num
    linarith
  have hA : ((2 * ⌊3 * c / lam⌋₊ + 1 : ℕ) : ℝ) ≤ 6 * c * Y ^ (0.8 : ℝ) + 1 := by
    have := Nat.floor_le (show 0 ≤ 3 * c / lam by positivity)
    push_cast
    have h6 : 3 * c / lam ≤ 3 * c * Y ^ (0.8 : ℝ) := by
      have : 3 * c / lam = 3 * c * (1 / lam) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hl1' (by positivity)
    linarith
  have hB : ((2 * ⌊2 * c * Y * lam⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * c * Y ^ (1 / 2 : ℝ) + 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * c * Y * lam by positivity)
    push_cast
    have h4 : 2 * c * Y * lam ≤ 2 * c * Y ^ (1 / 2 : ℝ) := by
      have e : 2 * c * Y * lam = 2 * c * (Y * lam) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left hYl (by positivity)
    linarith
  have hAB : ((2 * ⌊3 * c / lam⌋₊ + 1 : ℕ) : ℝ) * ((2 * ⌊2 * c * Y * lam⌋₊ + 1 : ℕ) : ℝ) ≤
      48 * c ^ 2 * Y + 8 * c * Y ^ (1 / 2 : ℝ) + 6 * c * Y ^ (0.8 : ℝ) + 1 := by
    have hA' := Nat.floor_le (show 0 ≤ 3 * c / lam by positivity)
    have hB' := Nat.floor_le (show 0 ≤ 2 * c * Y * lam by positivity)
    push_cast
    have e1 : (2 * (⌊3 * c / lam⌋₊ : ℝ) + 1) * (2 * ⌊2 * c * Y * lam⌋₊ + 1) ≤
        (6 * c / lam + 1) * (4 * c * Y * lam + 1) := by
      have h6 : 2 * (⌊3 * c / lam⌋₊ : ℝ) ≤ 6 * c / lam := by
        have : 6 * c / lam = 2 * (3 * c / lam) := by ring
        linarith
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have e2 : (6 * c / lam + 1) * (4 * c * Y * lam + 1) =
        24 * c ^ 2 * Y + 6 * c / lam + 4 * c * (Y * lam) + 1 := by
      field_simp; ring
    have e3 : 6 * c / lam ≤ 6 * c * Y ^ (0.8 : ℝ) := by
      have : 6 * c / lam = 6 * c * (1 / lam) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hl1' (by positivity)
    have e4 : 4 * c * (Y * lam) ≤ 4 * c * Y ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hYl (by positivity)
    have e5 : (0 : ℝ) ≤ 24 * c ^ 2 * Y := by positivity
    have e6 : (0 : ℝ) ≤ 4 * c * Y ^ (1 / 2 : ℝ) := by
      have := Real.rpow_nonneg hY0.le (1 / 2 : ℝ); positivity
    nlinarith
  calc ((T.filter (fun v => (p : ℤ) ∣ a₀ * v.1 + b₀ * v.2)).card : ℝ)
      ≤ (((intervaloZ ⌊3 * c / lam⌋₊ ×ˢ intervaloZ ⌊2 * c * Y * lam⌋₊).filter
        (fun k : ℤ × ℤ => (p : ℤ) ∣ α' * k.1 + β' * k.2)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := hcc
    _ ≤ _ := by
        have := div_le_div_of_nonneg_right hAB hp0.le
        linarith

end H1Lichtman

#print axioms H1Lichtman.linP_cong
#print axioms H1Lichtman.conta_reta
