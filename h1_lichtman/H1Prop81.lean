/-
# A Proposição 8.1 de Lichtman como hipótese, e a sua forma por classes de resíduo   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo escreve a Proposição 8.1 (cancelamento do
  Möbius áspero contra caracteres de Dirichlet) e deduz a forma por classes de resíduo mod q usada nos
  arcos maiores.

DEFINIÇÕES
  Prop81 ζ : para δ, B, C, A > 0 existem K, x₀ tais que, para x ≥ x₀, x^δ ≤ D ≤ 3x, todo intervalo
             (u, v] ⊆ [D, 2D], 1 ≤ q ≤ (log x)^B, todo caractere χ mod q e |t| ≤ x^C:
             |Σ_{d ∈ (u,v]} μ(d)R_z(d)χ(d)d^{−it}| ≤ K·D·(log x)^{−A},  z = exp((log x)^ζ).

O QUE ESTÁ PROVADO (por hipótese)
  * `prop81_classe` : 0 < ζ e Prop81 ζ ⟹ a mesma cota para Σ_{d ∈ (u,v], d ≡ ρ (mod q)} μ(d)R_z(d)d^{−it},
                      para toda classe ρ mod q (classes não invertíveis dão soma zero para x grande).

HIPÓTESES (não provadas aqui)
  * `Prop81 ζ`.

DE ONDE VÊM AS HIPÓTESES
  * `Prop81`: Lichtman, arXiv 2611.28392, Proposição 8.1 = Lü–Wang–Wu, arXiv 2610.20242, Proposição 2.2
    e (2.5) (com ζ no lugar de 0,24 e D ≤ 3x), adaptação de Matomäki–Shao–Tao–Teräväinen (Forum Math. Pi
    2023), Lema 3.9(ii); o cancelamento vem da região livre de zeros de Vinogradov–Korobov para
    L-funções de Dirichlet. Usamos a forma sem peso w (Lichtman (8.1) com w = 1) e d^{−it} no lugar de
    d^{it} (o supremo é sobre |t| ≤ x^C, simétrico).
-/
import H1Energia
import H1Assintotica
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic

open Finset Filter

namespace H1Lichtman

open CotaDoVazamento

/-- **Proposição 8.1 de Lichtman** (forma (2.5) de Lü–Wang–Wu, sem peso). -/
def Prop81 (ζ : ℝ) : Prop :=
  ∀ δ B C A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < A →
    ∃ K x₀ : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ D : ℝ, x ^ δ ≤ D → D ≤ 3 * x →
      ∀ u v : ℕ, (∀ d ∈ Ioc u v, D ≤ d ∧ (d : ℝ) ≤ 2 * D) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ x ^ C →
        ‖∑ d ∈ Ioc u v, ((nuZ (zz ζ x) d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖
          ≤ K * D * (Real.log x) ^ (-A)

/-- Um divisor primo de `d` que também divide `q` impede `d` de ser `z`-áspero quando `q ≤ z`. -/
theorem nuZ_zero_de_nao_unidade {z : ℝ} {q d : ℕ} (hq : 1 ≤ q) (hqz : (q : ℝ) ≤ z)
    (h : ¬ IsUnit ((d : ℕ) : ZMod q)) : nuZ z d = 0 := by
  rw [nuZ_apply, Rz_apply]
  by_cases hd : d = 0
  · subst hd; simp
  have hnc : ¬ Nat.Coprime d q := by
    intro hc
    exact h ((ZMod.isUnit_iff_coprime d q).mpr hc)
  obtain ⟨p, hp, hpd, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hnasp : ¬ aspero z d := by
    intro ha
    have := ha.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩)
    have hpq' : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hpq
    linarith
  simp [hnasp]

/-- **A Proposição 8.1 por classes de resíduo.** -/
theorem prop81_classe {ζ : ℝ} (hζ : 0 < ζ) (h81 : Prop81 ζ) {δ B C A : ℝ} (hδ : 0 < δ)
    (hB : 0 < B) (hC : 0 < C) (hA : 0 < A) :
    ∃ K x₀ : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ D : ℝ, x ^ δ ≤ D → D ≤ 3 * x →
      ∀ u v : ℕ, (∀ d ∈ Ioc u v, D ≤ d ∧ (d : ℝ) ≤ 2 * D) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      ∀ ρ : ZMod q, ∀ t : ℝ, |t| ≤ x ^ C →
        ‖∑ d ∈ Ioc u v, (if ((d : ℕ) : ZMod q) = ρ then (1 : ℂ) else 0) *
            ((nuZ (zz ζ x) d : ℝ) : ℂ) * en d t‖ ≤ K * D * (Real.log x) ^ (-A) := by
  obtain ⟨K, x₀, hK, hmain⟩ := h81 δ B C A hδ hB hC hA
  -- (log x)^B ≤ z = exp((log x)^ζ) para x grande
  have hev := tendsto_log_nat.eventually (pot_le_exp hζ one_pos 1 B)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hev
  refine ⟨K, max (max x₀ x₁) 1, hK, fun x hx D hD1 hD2 u v hI q hq hqB ρ t ht => ?_⟩
  have hx0 : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hqz : (q : ℝ) ≤ zz ζ x := by
    have := hx₁ x hx1
    simp only [one_mul] at this
    unfold zz
    linarith
  have hKD : 0 ≤ K * D * (Real.log x) ^ (-A) := by
    have hD0 : 0 ≤ D := le_trans (Real.rpow_nonneg (by linarith) δ) hD1
    have hL0 : 0 ≤ Real.log x := Real.log_nonneg hxpos
    have : 0 ≤ (Real.log x) ^ (-A) := Real.rpow_nonneg hL0 _
    positivity
  haveI : NeZero q := ⟨by omega⟩
  by_cases hρ : IsUnit ρ
  · -- ortogonalidade
    have horto : ∀ d : ℕ, (if ((d : ℕ) : ZMod q) = ρ then (1 : ℂ) else 0)
        = ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ ρ⁻¹ * χ (d : ZMod q) := by
      intro d
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hρ]
      have htot : (q.totient : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
      by_cases hdr : ((d : ℕ) : ZMod q) = ρ
      · rw [if_pos hdr, if_pos hdr.symm, inv_mul_cancel₀ htot]
      · rw [if_neg hdr, if_neg (Ne.symm hdr), mul_zero]
    have e : ∑ d ∈ Ioc u v, (if ((d : ℕ) : ZMod q) = ρ then (1 : ℂ) else 0) *
            ((nuZ (zz ζ x) d : ℝ) : ℂ) * en d t
        = ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ ρ⁻¹ *
            ∑ d ∈ Ioc u v, ((nuZ (zz ζ x) d : ℝ) : ℂ) * χ (d : ZMod q) * en d t := by
      simp_rw [horto, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [e, norm_mul]
    have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
      have := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      rw [Nat.card_eq_fintype_card] at this
      exact_mod_cast this
    have htot0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hsum : ‖∑ χ : DirichletCharacter ℂ q, χ ρ⁻¹ *
          ∑ d ∈ Ioc u v, ((nuZ (zz ζ x) d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖
        ≤ (q.totient : ℝ) * (K * D * (Real.log x) ^ (-A)) := by
      refine (norm_sum_le _ _).trans ?_
      have hcada : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
          ‖χ ρ⁻¹ * ∑ d ∈ Ioc u v, ((nuZ (zz ζ x) d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖
            ≤ K * D * (Real.log x) ^ (-A) := by
        intro χ _
        rw [norm_mul]
        have h1 : ‖χ ρ⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have h2 := hmain x hx0 D hD1 hD2 u v hI q hq hqB χ t ht
        calc ‖χ ρ⁻¹‖ * ‖∑ d ∈ Ioc u v, ((nuZ (zz ζ x) d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖
            ≤ 1 * (K * D * (Real.log x) ^ (-A)) :=
              mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      refine (Finset.sum_le_sum hcada).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hinv : ‖((q.totient : ℂ))⁻¹‖ = (q.totient : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    rw [hinv]
    calc (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, χ ρ⁻¹ *
          ∑ d ∈ Ioc u v, ((nuZ (zz ζ x) d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖
        ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * (K * D * (Real.log x) ^ (-A))) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr htot0.le)
      _ = K * D * (Real.log x) ^ (-A) := by field_simp
  · -- classe não invertível: todos os termos são zero
    have hzero : ∀ d ∈ Ioc u v, (if ((d : ℕ) : ZMod q) = ρ then (1 : ℂ) else 0) *
        ((nuZ (zz ζ x) d : ℝ) : ℂ) * en d t = 0 := by
      intro d _
      by_cases hdr : ((d : ℕ) : ZMod q) = ρ
      · rw [nuZ_zero_de_nao_unidade hq hqz (by rw [hdr]; exact hρ)]; simp
      · rw [if_neg hdr]; simp
    rw [Finset.sum_eq_zero hzero, norm_zero]
    exact hKD

end H1Lichtman

#print axioms H1Lichtman.nuZ_zero_de_nao_unidade
#print axioms H1Lichtman.prop81_classe
