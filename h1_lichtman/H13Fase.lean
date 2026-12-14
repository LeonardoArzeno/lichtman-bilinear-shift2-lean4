/-
# A fase da aresta crua com primo que volta, e "no máximo dois"   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Lichtman (11.12)–(11.13) no deslocamento 2: na aresta crua
  (det(v, v') = 2(d·a − c₀)), um primo p que volta com a reta ℓ força o resíduo de j₀ módulo p, e a janela
  x'/x ∈ [1/16, 16] põe 2U·r_v num intervalo de comprimento 16/p módulo 1 (U = d·a/p). Com a separação do
  segundo teste, há no máximo dois valores de U.

DEFINIÇÕES
  jEstrela v p ℓ c₀ = o resíduo de 2c₀·G₀·F₀^{−1} módulo p (F₀ = coefA·x + coefB·y, G₀ = o mesmo em w*).
  theta0 v p ℓ c₀ = (j* + 2c₀·r_v)/p.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `no_maximo_dois` : se |(U − U')r − k| ≥ 2ε para U ≠ U' e todo inteiro k, e cada 2U·r está em
    [θ, θ + ε] módulo 1, então há no máximo dois U (ε > 0).
  * `fase_alvo` : se det(v, v') = 2(D − c₀), p | D, p ∤ 2c₀, v' na reta ℓ módulo p e x'/x ∈ [1/16, 16],
    então existe m ∈ ℤ com θ₀ − 16/p ≤ 2(D/p)·r_v − m ≤ θ₀.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * p | D: o primo que volta divide o produto que chega; p ∤ 2c₀: ele não está ativo na fonte
    (consistência da memória) e é ímpar; a reta: `fatorChega`; a janela: a caixa dos vetores.
-/
import H13Maior
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. No máximo dois valores de `U` -/

/-- **No máximo dois** (deslocamento 2): se as diferenças `(U − U')·r` distam ≥ 2ε de todo inteiro e
cada `2U·r` cai, módulo 1, em `[θ, θ + ε]`, então há no máximo dois valores de `U`. -/
theorem no_maximo_dois {r θ ε : ℝ} (hε : 0 < ε) (𝒰 : Finset ℤ)
    (hsep : ∀ U ∈ 𝒰, ∀ U' ∈ 𝒰, U ≠ U' → ∀ k : ℤ, 2 * ε ≤ |((U - U' : ℤ) : ℝ) * r - k|)
    (hadm : ∀ U ∈ 𝒰, ∃ m : ℤ, θ ≤ 2 * (U : ℝ) * r - m ∧ 2 * (U : ℝ) * r - m ≤ θ + ε) :
    𝒰.card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨U₁, h1, U₂, h2, U₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hc
  obtain ⟨m₁, hm1a, hm1b⟩ := hadm U₁ h1
  obtain ⟨m₂, hm2a, hm2b⟩ := hadm U₂ h2
  obtain ⟨m₃, hm3a, hm3b⟩ := hadm U₃ h3
  -- uma diferença par contradiz a separação
  have hpar : ∀ (Ua Ub : ℤ), Ua ∈ 𝒰 → Ub ∈ 𝒰 → Ua ≠ Ub → ∀ ma mb : ℤ,
      θ ≤ 2 * (Ua : ℝ) * r - ma → 2 * (Ua : ℝ) * r - ma ≤ θ + ε →
      θ ≤ 2 * (Ub : ℝ) * r - mb → 2 * (Ub : ℝ) * r - mb ≤ θ + ε → ¬ Even (ma - mb) := by
    intro Ua Ub hUa hUb hne ma mb ha1 ha2 hb1 hb2 hev
    obtain ⟨k, hk⟩ := hev
    have hs := hsep Ua hUa Ub hUb hne k
    have hkr : ((ma - mb : ℤ) : ℝ) = 2 * k := by rw [hk]; push_cast; ring
    have e : ((Ua - Ub : ℤ) : ℝ) * r - k =
        ((2 * (Ua : ℝ) * r - ma) - (2 * (Ub : ℝ) * r - mb)) / 2 := by
      push_cast at hkr ⊢
      have : (ma : ℝ) - mb = 2 * k := hkr
      linarith [this]
    rw [e, abs_div, abs_two] at hs
    have h4 : |(2 * (Ua : ℝ) * r - ma) - (2 * (Ub : ℝ) * r - mb)| ≤ ε := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have o12 : Odd (m₁ - m₂) :=
    Int.not_even_iff_odd.mp (hpar U₁ U₂ h1 h2 h12 m₁ m₂ hm1a hm1b hm2a hm2b)
  have o23 : Odd (m₂ - m₃) :=
    Int.not_even_iff_odd.mp (hpar U₂ U₃ h2 h3 h23 m₂ m₃ hm2a hm2b hm3a hm3b)
  have e13 : Even (m₁ - m₃) := by
    have := o12.add_odd o23
    rwa [show m₁ - m₂ + (m₂ - m₃) = m₁ - m₃ by ring] at this
  exact hpar U₁ U₃ h1 h3 h13 m₁ m₃ hm1a hm1b hm3a hm3b e13

/-! ## 2. A fase do alvo de uma aresta crua com primo que volta -/

/-- O resíduo `j* ≡ 2c₀G₀·F₀^{−1} (mod p)`. -/
noncomputable def jEstrela (v : ℕ × ℕ) (p ℓ : ℕ) (c₀ : ℤ) : ℤ :=
  (((2 * c₀ * (coefA p ℓ * (wstar v).1 + coefB p ℓ * (wstar v).2) : ℤ) : ZMod p) *
    ((coefA p ℓ * v.1 + coefB p ℓ * v.2 : ℤ) : ZMod p)⁻¹).val

/-- O centro do intervalo da fase: `θ₀ = (j* + 2c₀·r_v)/p`. -/
noncomputable def theta0 (v : ℕ × ℕ) (p ℓ : ℕ) (c₀ : ℤ) : ℝ :=
  ((jEstrela v p ℓ c₀ : ℝ) + 2 * c₀ * rV v) / p

/-- **A fase do alvo** (Lichtman (11.12), deslocamento 2): se `det(v, v') = 2(D − c₀)` com `p | D`,
`p ∤ 2c₀`, `v'` na reta `ℓ` módulo `p` e `x'/x ∈ [1/16, 16]`, então `2(D/p)·r_v` está, módulo 1,
em `[θ₀ − 16/p, θ₀]`, com `θ₀` que só depende de `(v, p, ℓ, c₀)`. -/
theorem fase_alvo {v v' : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) {p : ℕ}
    (hp : p.Prime) {c₀ D : ℤ} (hpD : (p : ℤ) ∣ D) (hpc : ¬ (p : ℤ) ∣ 2 * c₀)
    (hdet : detN v v' = 2 * (D - c₀)) {ℓ : ℕ}
    (hlin : (p : ℤ) ∣ coefA p ℓ * v'.1 + coefB p ℓ * v'.2)
    (hbox1 : (1 / 16 : ℝ) ≤ (v'.1 : ℝ) / v.1) (hbox2 : (v'.1 : ℝ) / v.1 ≤ 16) :
    ∃ m : ℤ, theta0 v p ℓ c₀ - 16 / p ≤ 2 * ((D / p : ℤ) : ℝ) * rV v - m ∧
      2 * ((D / p : ℤ) : ℝ) * rV v - m ≤ theta0 v p ℓ c₀ := by
  haveI := Fact.mk hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx0 : (0 : ℝ) < v.1 := by exact_mod_cast hx
  set F₀ : ℤ := coefA p ℓ * v.1 + coefB p ℓ * v.2 with hF₀
  set G₀ : ℤ := coefA p ℓ * (wstar v).1 + coefB p ℓ * (wstar v).2 with hG₀
  set j₀ : ℤ := detZ (zv v') (wstar v) with hj₀
  have hw := det_wstar hx hcop
  have e := decomp_cramer hw (zv v')
  have ex : (v'.1 : ℤ) = detZ (zv v) (zv v') * (wstar v).1 + j₀ * v.1 := by
    have := congrArg Prod.fst e
    simp only [zv, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
    exact this
  have ey : (v'.2 : ℤ) = detZ (zv v) (zv v') * (wstar v).2 + j₀ * v.2 := by
    have := congrArg Prod.snd e
    simp only [zv, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
    exact this
  rw [← detN_eq_detZ, hdet] at ex ey
  -- a congruência j₀·F₀ ≡ 2c₀·G₀ (mod p)
  have hcong : (p : ℤ) ∣ j₀ * F₀ - 2 * c₀ * G₀ := by
    obtain ⟨u, hu⟩ := hpD
    have e2 : j₀ * F₀ - 2 * c₀ * G₀ =
        (coefA p ℓ * v'.1 + coefB p ℓ * v'.2) - (p : ℤ) * (2 * u * G₀) := by
      rw [ex, ey, hu, hF₀, hG₀]; ring
    rw [e2]
    exact dvd_sub hlin (dvd_mul_right _ _)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hF : ¬ (p : ℤ) ∣ F₀ := by
    intro hF
    have hG : (p : ℤ) ∣ G₀ := by
      have h1 : (p : ℤ) ∣ 2 * c₀ * G₀ := by
        have := dvd_sub (dvd_mul_of_dvd_right hF j₀) hcong
        rwa [sub_sub_cancel] at this
      exact (hpp.dvd_or_dvd h1).resolve_left hpc
    have hw' := hw
    unfold detZ zv at hw'
    simp only at hw'
    apply coef_nao_dvd hp ℓ
    constructor
    · have e3 : coefA p ℓ = (wstar v).2 * F₀ - (v.2 : ℤ) * G₀ := by
        rw [hF₀, hG₀]; linear_combination (-coefA p ℓ) * hw'
      rw [e3]; exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right hG _)
    · have e3 : coefB p ℓ = (v.1 : ℤ) * G₀ - (wstar v).1 * F₀ := by
        rw [hF₀, hG₀]; linear_combination (-coefB p ℓ) * hw'
      rw [e3]; exact dvd_sub (dvd_mul_of_dvd_right hG _) (dvd_mul_of_dvd_right hF _)
  -- j₀ ≡ j* (mod p)
  have hFz : ((F₀ : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hF
  have hj : (p : ℤ) ∣ j₀ - jEstrela v p ℓ c₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hcong
    unfold jEstrela
    rw [← hF₀, ← hG₀]
    push_cast at hc ⊢
    rw [ZMod.natCast_val, ZMod.cast_id', id]
    field_simp
    linear_combination hc
  obtain ⟨m₀, hm₀⟩ := hj
  obtain ⟨U, hU⟩ := hpD
  have hDU : D / (p : ℤ) = U := by
    rw [hU]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.pos.ne')
  have hr' : (v'.1 : ℝ) / v.1 = (j₀ : ℝ) - 2 * ((D : ℝ) - c₀) * rV v := by
    have ex' : (v'.1 : ℝ) = 2 * ((D : ℝ) - c₀) * ((wstar v).1 : ℝ) + (j₀ : ℝ) * v.1 := by
      exact_mod_cast ex
    rw [ex', rV_eq]
    unfold wstar
    push_cast
    field_simp
    ring
  have hj0 : (j₀ : ℝ) = jEstrela v p ℓ c₀ + p * m₀ := by
    have : j₀ = jEstrela v p ℓ c₀ + p * m₀ := by linarith [hm₀]
    exact_mod_cast this
  have hDr' : (D : ℝ) = p * U := by rw [hU]; push_cast; ring
  refine ⟨m₀, ?_, ?_⟩
  · rw [hDU]
    unfold theta0
    rw [← sub_div, div_le_iff₀ hp0]
    have h2 := hbox2
    rw [hr', hj0, hDr'] at h2
    nlinarith [h2]
  · rw [hDU]
    unfold theta0
    rw [le_div_iff₀ hp0]
    have h1 := hbox1
    rw [hr', hj0, hDr'] at h1
    nlinarith [h1]

end H1Lichtman

#print axioms H1Lichtman.no_maximo_dois
#print axioms H1Lichtman.fase_alvo
