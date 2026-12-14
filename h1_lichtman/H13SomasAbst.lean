/-
# Somas abstratas sobre alvos e fontes de uma transição   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". As reorganizações de soma de `linha_transM` e `coluna_transM`
  (H13Cruas) em forma abstrata, para reaproveitar nas cotas de Schur das arestas ligadas (Lichtman (11.13)–(11.14)).

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_alvos_abst` : para s e c fixos, se F(s') ≠ 0 implica compat e memória = memNova, e
    F(s') ≤ G(v', a) (a = primos que chegam), então Σ_{s'} F ≤ Σ_{(v',a) ∈ caixa × 𝒜} G.
  * `soma_fontes_abst` : para s' e c fixos, se F(s) ≠ 0 implica compat, memNova e as retas guardadas dos
    primos promovidos, e F(s) ≤ G(v, b, I) (b = primos que saem, I = promoções), então
    Σ_s F ≤ Σ_{(v,b,I) ∈ caixa × 𝒜 × 𝒫(J)} G.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * das condições de `transM` (H13Memoria) e de `decomp_fonte` (H13Cruas).
-/
import H13ContaReta
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. Somas abstratas sobre alvos e fontes -/

open Classical in
/-- **Soma sobre os alvos**: para `s` e `c` fixos, o alvo é determinado por `(v', a)`. -/
theorem soma_alvos_abst {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (F : O.SM Dd B → ℝ)
    (hF0 : ∀ s', 0 ≤ F s')
    (hFsupp : ∀ s', F s' ≠ 0 → compat c.1 s.1.2.1 s'.1.2.1 ∧
      s'.1.2.2 = O.memNova s.1.2.2 c s.1.1 s.1.2.1 s'.1.2.1)
    (G : (ℕ × ℕ) × (O.J → ℕ) → ℝ) (hG0 : ∀ y, 0 ≤ G y)
    (hFG : ∀ s', F s' ≤ G (s'.1.1, bPos s'.1.2.1 c.1)) :
    ∑ s', F s' ≤ ∑ y ∈ O.caixaV Dd ×ˢ Afam O.α O.x O.J, G y := by
  set supp := Finset.univ.filter (fun s' : O.SM Dd B => F s' ≠ 0) with hsupp
  set φ : O.SM Dd B → (ℕ × ℕ) × (O.J → ℕ) := fun s' => (s'.1.1, bPos s'.1.2.1 c.1) with hφ
  have hφinj : Set.InjOn φ supp := by
    intro s1 h1 s2 h2 h12
    rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
    obtain ⟨hc1, hm1⟩ := hFsupp s1 h1.2
    obtain ⟨hc2, hm2⟩ := hFsupp s2 h2.2
    have h12' : (s1.1.1, bPos s1.1.2.1 c.1) = (s2.1.1, bPos s2.1.2.1 c.1) := h12
    have hv12 : s1.1.1 = s2.1.1 := congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) => z.1) h12'
    have hb12 : bPos s1.1.2.1 c.1 = bPos s2.1.2.1 c.1 :=
      congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) => z.2) h12'
    have hd12 : dPos s1.1.2.1 c.1 = dPos s2.1.2.1 c.1 := by rw [hc1.1, hc2.1]
    have ht12 : s1.1.2.1 = s2.1.2.1 := by
      rw [← ins_bPos_dPos s1.1.2.1 c.1, ← ins_bPos_dPos s2.1.2.1 c.1, hb12, hd12]
    have hP12 : s1.1.2.2 = s2.1.2.2 := by rw [hm1, hm2, ht12]
    exact Subtype.ext (Prod.ext hv12 (Prod.ext ht12 hP12))
  calc ∑ s', F s' = ∑ s' ∈ supp, F s' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun s' _ => ?_)
        split_ifs with h
        · rfl
        · push Not at h; exact h
    _ ≤ ∑ s' ∈ supp, G (φ s') := Finset.sum_le_sum (fun s' _ => hFG s')
    _ = ∑ y ∈ supp.image φ, G y := (Finset.sum_image hφinj).symm
    _ ≤ ∑ y ∈ O.caixaV Dd ×ˢ Afam O.α O.x O.J, G y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_product.mpr ⟨SM_caixa s', bPos_mem_Afam (mem_SM s').1 c.1⟩
        · intro y _ _; exact hG0 y

open Classical in
/-- **Soma sobre as fontes**: para `s'` e `c` fixos, a fonte é determinada por `(v, b, I)`. -/
theorem soma_fontes_abst {Dd : ℝ} {B : ℕ} (s' : O.SM Dd B) (c : O.Escolha) (F : O.SM Dd B → ℝ)
    (hF0 : ∀ s, 0 ≤ F s)
    (hFsupp : ∀ s, F s ≠ 0 → compat c.1 s.1.2.1 s'.1.2.1 ∧
      s'.1.2.2 = O.memNova s.1.2.2 c s.1.1 s.1.2.1 s'.1.2.1 ∧
      ∀ i : O.J, ∀ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 → ℓ = linP (s'.1.2.1 i (c.1 i)) s'.1.1)
    (G : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J → ℝ) (hG0 : ∀ y, 0 ≤ G y)
    (hFG : ∀ s, F s ≤ G (s.1.1, bPos s.1.2.1 c.1,
      Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2))) :
    ∑ s, F s ≤ ∑ y ∈ O.caixaV Dd ×ˢ (Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (Finset O.J))),
      G y := by
  set supp := Finset.univ.filter (fun s : O.SM Dd B => F s ≠ 0) with hsupp
  set ψ : O.SM Dd B → (ℕ × ℕ) × (O.J → ℕ) × Finset O.J := fun s =>
    (s.1.1, bPos s.1.2.1 c.1,
      Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2)) with hψ
  have hψinj : Set.InjOn ψ supp := by
    intro s1 h1 s2 h2 h12
    rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
    obtain ⟨hc1, hm1, hl1⟩ := hFsupp s1 h1.2
    obtain ⟨hc2, hm2, hl2⟩ := hFsupp s2 h2.2
    have h12' : (s1.1.1, bPos s1.1.2.1 c.1,
        Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s1.1.2.2)) =
        (s2.1.1, bPos s2.1.2.1 c.1,
        Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s2.1.2.2)) := h12
    have hv12 : s1.1.1 = s2.1.1 :=
      congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J => z.1) h12'
    have hb12 : bPos s1.1.2.1 c.1 = bPos s2.1.2.1 c.1 :=
      congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J => z.2.1) h12'
    have hI12 := congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J => z.2.2) h12'
    have ht12 : s1.1.2.1 = s2.1.2.1 := by
      rw [← ins_bPos_dPos s1.1.2.1 c.1, ← ins_bPos_dPos s2.1.2.1 c.1, hb12, ← hc1.1, ← hc2.1]
    have hP12 : s1.1.2.2 = s2.1.2.2 := by
      rw [decomp_fonte s1 s' c hm1 hl1, decomp_fonte s2 s' c hm2 hl2, ht12, hv12]
      simp only at hI12
      rw [hI12]
    exact Subtype.ext (Prod.ext hv12 (Prod.ext ht12 hP12))
  calc ∑ s, F s = ∑ s ∈ supp, F s := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        split_ifs with h
        · rfl
        · push Not at h; exact h
    _ ≤ ∑ s ∈ supp, G (ψ s) := Finset.sum_le_sum (fun s _ => hFG s)
    _ = ∑ y ∈ supp.image ψ, G y := (Finset.sum_image hψinj).symm
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_product.mpr ⟨SM_caixa s, Finset.mem_product.mpr
            ⟨bPos_mem_Afam (mem_SM s).1 c.1, Finset.mem_univ _⟩⟩
        · intro y _ _; exact hG0 y

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.soma_alvos_abst
#print axioms H1Lichtman.DadosOp.soma_fontes_abst
