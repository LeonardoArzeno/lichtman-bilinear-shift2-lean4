/-
# Vetores de ℤ², determinantes e retas módulo p   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean". Sub-etapa 1.3.1 (ferramentas): os fatos sobre vetores
  inteiros usados em Lü–Wang–Wu (arXiv 2610.20242) §§4.2–4.4: a decomposição (4.40), o reticulado
  Λ_D das retas prescritas nos primos compartilhados e a contagem (4.49).

DEFINIÇÕES
  detZ (de H13Determinante): det(k, ℓ) = k₁ℓ₂ − k₂ℓ₁.
  As "retas módulo p" são escritas por determinantes: z e z′ estão na mesma reta de F_p² quando
  p | det(z, z′).

O QUE ESTÁ PROVADO
  * `detZ_anti`, `detZ_self`, `detZ_add_right`, `detZ_smul_right`: propriedades do determinante.
  * `decomp_cramer` ((4.40)): se det(z, w) = 1 então z′ = det(z, z′)·w + det(z′, w)·z.
  * `dvd_de_primos`: D sem fator quadrado e todo primo de D divide k ⟹ D | k.
  * `reticulado_D`: D sem fator quadrado, det(z*, w*) = 1, todo primo p | D divide det(z*, z) ⟹
    z = h·z* + k·w* com D | k.
  * `conta_classe`: #{ℓ ∈ [−B, B] : ℓ ≡ r (mod p)} ≤ (2B + 1)/p + 1.
  * `conta_congruencia` ((4.49)): p primo, p ∤ b₀ ⟹
    #{(h, ℓ) ∈ [−A, A] × [−B, B] : p | a₀h + b₀ℓ} ≤ (2A + 1)·((2B + 1)/p + 1).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H13Determinante
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. O determinante -/

theorem detZ_anti (k ℓ : ℤ × ℤ) : detZ k ℓ = -detZ ℓ k := by unfold detZ; ring

theorem detZ_self (k : ℤ × ℤ) : detZ k k = 0 := by unfold detZ; ring

theorem detZ_add_right (k ℓ m : ℤ × ℤ) : detZ k (ℓ + m) = detZ k ℓ + detZ k m := by
  unfold detZ; simp only [Prod.fst_add, Prod.snd_add]; ring

theorem detZ_smul_right (k ℓ : ℤ × ℤ) (c : ℤ) : detZ k (c • ℓ) = c * detZ k ℓ := by
  unfold detZ; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- **A decomposição de Cramer** ((4.40) de LWW). -/
theorem decomp_cramer {z w : ℤ × ℤ} (hzw : detZ z w = 1) (z' : ℤ × ℤ) :
    z' = detZ z z' • w + detZ z' w • z := by
  unfold detZ at hzw ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-z'.1) * hzw
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (-z'.2) * hzw

/-! ## 2. O reticulado Λ_D -/

theorem dvd_de_primos {D : ℕ} (hD : Squarefree D) {k : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ∣ D → (p : ℤ) ∣ k) : (D : ℤ) ∣ k := by
  rw [Int.natCast_dvd]
  rw [← Nat.prod_primeFactors_of_squarefree hD]
  refine Finset.prod_primes_dvd k.natAbs (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    (fun p hp => ?_)
  have := h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  exact Int.natCast_dvd.mp this

/-- **O reticulado Λ_D** ((4.42) de LWW): as condições de reta nos primos de `D` dão
`z = h z* + k w*` com `D | k`. -/
theorem reticulado_D {D : ℕ} (hD : Squarefree D) {zs ws : ℤ × ℤ} (hzw : detZ zs ws = 1)
    {z : ℤ × ℤ} (h : ∀ p : ℕ, p.Prime → p ∣ D → (p : ℤ) ∣ detZ zs z) :
    ∃ hh k : ℤ, (D : ℤ) ∣ k ∧ z = hh • zs + k • ws := by
  refine ⟨detZ z ws, detZ zs z, dvd_de_primos hD h, ?_⟩
  rw [add_comm]
  exact decomp_cramer hzw z

/-! ## 3. Contagens em classes de resíduo -/

/-- Num intervalo de inteiros, uma classe de resíduo módulo `p` tem no máximo (comprimento)/p + 1
elementos. -/
theorem card_intervaloZ (A : ℕ) : (intervaloZ A).card = 2 * A + 1 := by
  unfold intervaloZ
  rw [Int.card_Ico, show (A : ℤ) + 1 - -(A : ℤ) = ((2 * A + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

theorem conta_classe (B : ℕ) {p : ℕ} (hp : 0 < p) (r : ℤ) :
    (((intervaloZ B).filter (fun ℓ => (p : ℤ) ∣ ℓ - r)).card : ℝ) ≤
      ((2 * B + 1 : ℕ) : ℝ) / p + 1 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hM : ((2 * B : ℕ) : ℤ) / (p : ℤ) = (((2 * B) / p : ℕ) : ℤ) := (Int.natCast_div _ _).symm
  have hmaps : ∀ ℓ ∈ (intervaloZ B).filter (fun ℓ => (p : ℤ) ∣ ℓ - r),
      (ℓ + B) / (p : ℤ) ∈ Finset.Icc (0 : ℤ) (((2 * B) / p : ℕ) : ℤ) := by
    intro ℓ hℓ
    rw [Finset.mem_filter, mem_intervaloZ] at hℓ
    rw [Finset.mem_Icc, ← hM]
    constructor
    · exact Int.ediv_nonneg (by linarith [hℓ.1.1]) hp0.le
    · exact Int.ediv_le_ediv hp0 (by push_cast; linarith [hℓ.1.2])
  have hinj : Set.InjOn (fun ℓ : ℤ => (ℓ + B) / (p : ℤ))
      ((intervaloZ B).filter (fun ℓ => (p : ℤ) ∣ ℓ - r) : Set ℤ) := by
    intro ℓ hℓ ℓ' hℓ' heq
    simp only at heq
    rw [Finset.mem_coe, Finset.mem_filter] at hℓ hℓ'
    have hd : (p : ℤ) ∣ (ℓ + B) - (ℓ' + B) := by
      have := dvd_sub hℓ.2 hℓ'.2
      rw [show ℓ - r - (ℓ' - r) = ℓ + B - (ℓ' + B) by ring] at this
      exact this
    have hmod : (ℓ + B) % (p : ℤ) = (ℓ' + B) % (p : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
    have e1 := Int.emod_add_mul_ediv (ℓ + B) p
    have e2 := Int.emod_add_mul_ediv (ℓ' + B) p
    rw [hmod, heq] at e1
    linarith
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc, sub_zero, show (((2 * B) / p : ℕ) : ℤ) + 1 = (((2 * B) / p + 1 : ℕ) : ℤ) by
    push_cast; ring, Int.toNat_natCast] at hcard
  have h1 : (((intervaloZ B).filter (fun ℓ => (p : ℤ) ∣ ℓ - r)).card : ℝ) ≤
      (((2 * B) / p + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  have h2 : (((2 * B) / p : ℕ) : ℝ) ≤ ((2 * B : ℕ) : ℝ) / p := Nat.cast_div_le
  have h3 : ((2 * B : ℕ) : ℝ) / p ≤ ((2 * B + 1 : ℕ) : ℝ) / p :=
    div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  push_cast at h1 h2 h3 ⊢
  linarith

/-- **A contagem (4.49)** de LWW: os pontos de uma caixa numa congruência linear módulo `p`. -/
theorem conta_congruencia (A B : ℕ) {p : ℕ} (hp : p.Prime) {a₀ b₀ : ℤ}
    (hb : ¬ (p : ℤ) ∣ b₀) :
    (((intervaloZ A ×ˢ intervaloZ B).filter
        (fun k : ℤ × ℤ => (p : ℤ) ∣ a₀ * k.1 + b₀ * k.2)).card : ℝ) ≤
      ((2 * A + 1 : ℕ) : ℝ) * (((2 * B + 1 : ℕ) : ℝ) / p + 1) := by
  have hp0 : 0 < p := hp.pos
  -- b₀ é invertível módulo p
  have hcop : IsCoprime b₀ (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_dvd_right b₀ (p : ℤ)
    rcases (Nat.dvd_prime hp).mp (by exact_mod_cast this) with h | h
    · exact h
    · exfalso; apply hb
      have hg : ((Int.gcd b₀ p : ℕ) : ℤ) ∣ b₀ := Int.gcd_dvd_left b₀ p
      rw [h] at hg; exact hg
  obtain ⟨u, v, huv⟩ := hcop
  -- para cada h, os ℓ formam uma classe: ℓ ≡ −u a₀ h (mod p)
  have hfib : ∀ h ∈ intervaloZ A, ((intervaloZ B).filter
      (fun ℓ => (p : ℤ) ∣ a₀ * h + b₀ * ℓ)) ⊆
      (intervaloZ B).filter (fun ℓ => (p : ℤ) ∣ ℓ - (-(u * a₀ * h))) := by
    intro h _ ℓ hℓ
    rw [Finset.mem_filter] at hℓ ⊢
    refine ⟨hℓ.1, ?_⟩
    obtain ⟨c, hc⟩ := hℓ.2
    refine ⟨u * c + v * ℓ, ?_⟩
    linear_combination (-ℓ) * huv + u * hc
  have hcard_eq : ((intervaloZ A ×ˢ intervaloZ B).filter
      (fun k : ℤ × ℤ => (p : ℤ) ∣ a₀ * k.1 + b₀ * k.2)).card =
      ∑ h ∈ intervaloZ A, ((intervaloZ B).filter (fun ℓ => (p : ℤ) ∣ a₀ * h + b₀ * ℓ)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard_eq, Nat.cast_sum]
  calc ∑ h ∈ intervaloZ A,
        (((intervaloZ B).filter (fun ℓ => (p : ℤ) ∣ a₀ * h + b₀ * ℓ)).card : ℝ)
      ≤ ∑ h ∈ intervaloZ A, (((2 * B + 1 : ℕ) : ℝ) / p + 1) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have h1 := Finset.card_le_card (hfib h hh)
        have h2 := conta_classe B hp0 (-(u * a₀ * h))
        calc (((intervaloZ B).filter (fun ℓ => (p : ℤ) ∣ a₀ * h + b₀ * ℓ)).card : ℝ)
            ≤ (((intervaloZ B).filter (fun ℓ => (p : ℤ) ∣ ℓ - (-(u * a₀ * h)))).card : ℝ) := by
              exact_mod_cast h1
          _ ≤ _ := h2
    _ = ((2 * A + 1 : ℕ) : ℝ) * (((2 * B + 1 : ℕ) : ℝ) / p + 1) := by
        rw [Finset.sum_const, card_intervaloZ, nsmul_eq_mul]

end H1Lichtman

#print axioms H1Lichtman.decomp_cramer
#print axioms H1Lichtman.reticulado_D
#print axioms H1Lichtman.conta_congruencia
