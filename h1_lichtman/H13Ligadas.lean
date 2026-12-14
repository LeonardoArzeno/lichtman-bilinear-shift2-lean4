/-
# A parte ligada da aresta média: crua − maior, e hK a partir das partes   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Lichtman (11.15): E = E^{limpa} + E^{ligada,crua} − E^{ligada,maior};
  a hipótese hK de `momento_medio_le` sai das três cotas de norma.

DEFINIÇÕES
  kLigado = transM nas escolhas que guardam algum primo ou promovem algum (o complemento de kLimpo).
  condT (abreviação) = a condição de `transM`;  pesoR = (nA+1)^{−k}·pesoT·∏ fatorChega.
  kBruto = kLigado com H^min trocado por [fase = 0];  kMaior = kLigado com H^min trocado por H^maj.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `transM_limpo_ligado` : transM = kLimpo + kLigado.
  * `ligado_eq` : kLigado = kBruto − kMaior (usa `bruto_eq` com a, b ∈ [Y, 4Y], dado pelo suporte de η).
  * `hK_de_partes` : se ‖kLimpo‖² ≤ ρL, ‖kBruto‖² ≤ ρR e ‖kMaior‖² ≤ ρM em L²(m), então
        ‖transM‖² ≤ 3(ρL + ρR + ρM).

HIPÓTESES (não provadas aqui)
  * `Hip` (suporte de η em [1, 4]); em `hK_de_partes`, as três cotas (a primeira é `norma_limpa`,
    H13ArestaLimpa; as outras duas são as cotas das arestas ligadas, Lichtman (11.13)–(11.14)).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (11.11), (11.13), (11.14).
-/
import H13ArestaLimpa
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. A parte ligada e a sua decomposição crua − maior -/

open Classical in
/-- **A parte ligada** da aresta média (Lichtman `link`): guarda algum primo ou promove algum. -/
noncomputable def kLigado (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 then 0
  else O.transM bwMedio Dd s.1 c s'.1

theorem transM_limpo_ligado {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    O.transM bwMedio Dd s.1 c s'.1 = O.kLimpo Dd s c s' + O.kLigado Dd s c s' := by
  unfold kLimpo kLigado
  split_ifs <;> ring

/-- A condição da transição. -/
abbrev condT (Dd : ℝ) (σ : O.EstM) (c : O.Escolha) (σ' : O.EstM) : Prop :=
  compat c.1 σ.2.1 σ'.2.1 ∧ Dd ≤ (prodTup (dPos σ.2.1 c.1) : ℝ) ∧
    (prodTup (dPos σ.2.1 c.1) : ℝ) < 2 * Dd ∧
    (prodTup (dPos σ.2.1 c.1) : ℤ) ∣ detN σ.1 σ'.1 ∧
    σ'.2.2 = O.memNova σ.2.2 c σ.1 σ.2.1 σ'.2.1 ∧
    O.bomL (σ.1, σ.2.1) ∧ O.bomL (σ'.1, σ'.2.1)

/-- O peso real da transição (sem o núcleo em `t`). -/
noncomputable def pesoR (Dd : ℝ) (σ : O.EstM) (c : O.Escolha) (σ' : O.EstM) : ℝ :=
  1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.pesoT Dd c.1 (σ.1, σ.2.1) (σ'.1, σ'.2.1) *
    ∏ i : O.J, fatorChega bwMedio σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1

open Classical in
theorem transM_eq (Dd : ℝ) (σ : O.EstM) (c : O.Escolha) (σ' : O.EstM) :
    O.transM bwMedio Dd σ c σ' = if O.condT Dd σ c σ' then
      (O.pesoR Dd σ c σ' : ℂ) * Hmin O.L O.A₀ O.Y (detN σ.1 σ'.1 / (prodTup (dPos σ.2.1 c.1) : ℤ))
        (aProd (bPos σ'.2.1 c.1)) (aProd (bPos σ.2.1 c.1)) else 0 := rfl

open Classical in
/-- O núcleo ligado bruto: `H^min` trocado pelo indicador `[fase = 0]`. -/
noncomputable def kBruto (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) then 0 else
  if O.condT Dd s.1 c s'.1 then
    (O.pesoR Dd s.1 c s'.1 : ℂ) *
      (if fase (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
          (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) = 0 then 1 else 0)
  else 0

open Classical in
/-- O núcleo ligado dos arcos maiores. -/
noncomputable def kMaior (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) then 0 else
  if O.condT Dd s.1 c s'.1 then
    (O.pesoR Dd s.1 c s'.1 : ℂ) * Hmaj O.L O.A₀ O.Y
      (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))
  else 0

/-- **Ligada = crua − maior** (Lichtman (11.15): `E^{link,min} = E^{link,raw} − E^{link,maj}`). -/
theorem ligado_eq {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) {Dd : ℝ} {B : ℕ}
    (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    O.kLigado Dd s c s' = O.kBruto Dd s c s' - O.kMaior Dd s c s' := by
  classical
  unfold kLigado kBruto kMaior
  by_cases h1 : c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2
  · rw [if_pos h1, if_pos h1, if_pos h1]; ring
  · rw [if_neg h1, if_neg h1, if_neg h1, transM_eq]
    by_cases h2 : O.condT Dd s.1 c s'.1
    · rw [if_pos h2, if_pos h2, if_pos h2]
      by_cases hA : O.η ((aProd (bPos s'.1.2.1 c.1) : ℝ) / O.Y) = 0
      · have : O.pesoR Dd s.1 c s'.1 = 0 := by
          unfold pesoR pesoT; rw [hA]; ring
        rw [this]; push_cast; ring
      · by_cases hB : O.η ((aProd (bPos s.1.2.1 c.1) : ℝ) / O.Y) = 0
        · have : O.pesoR Dd s.1 c s'.1 = 0 := by
            unfold pesoR pesoT; rw [hB]; ring
          rw [this]; push_cast; ring
        · obtain ⟨hA1, hA2⟩ := H.hηs _ hA
          obtain ⟨hB1, hB2⟩ := H.hηs _ hB
          have hY := H.hY
          have hA1' : O.Y ≤ ((aProd (bPos s'.1.2.1 c.1) : ℤ) : ℝ) := by
            push_cast; rwa [le_div_iff₀ hY, one_mul] at hA1
          have hA2' : (((aProd (bPos s'.1.2.1 c.1) : ℤ) : ℝ)) ≤ 4 * O.Y := by
            push_cast; rwa [div_le_iff₀ hY] at hA2
          have hB1' : O.Y ≤ ((aProd (bPos s.1.2.1 c.1) : ℤ) : ℝ) := by
            push_cast; rwa [le_div_iff₀ hY, one_mul] at hB1
          have hB2' : (((aProd (bPos s.1.2.1 c.1) : ℤ) : ℝ)) ≤ 4 * O.Y := by
            push_cast; rwa [div_le_iff₀ hY] at hB2
          rw [bruto_eq hY hA1' hA2' hB1' hB2']
          ring
    · rw [if_neg h2, if_neg h2, if_neg h2]; ring

/-! ## 2. hK a partir das partes -/

theorem opK_add3 {σ Ch : Type*} [Fintype σ] [Fintype Ch] (k k1 k2 k3 : σ → Ch → σ → ℂ)
    (hk : ∀ s c s', k s c s' = k1 s c s' + k2 s c s' - k3 s c s') (u : σ → ℂ) (s : σ) :
    opK k u s = opK k1 u s + opK k2 u s + (-(opK k3 u s)) := by
  unfold opK
  simp_rw [hk]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **hK a partir das três partes** (Lichtman (11.15)). -/
theorem hK_de_partes {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B : ℕ} {ρL ρR ρM : ℝ}
    (hL : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.kLimpo Dd s c s') u) ≤ ρL * norma2 (fun s => O.medM s.1) u)
    (hR : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.kBruto Dd s c s') u) ≤ ρR * norma2 (fun s => O.medM s.1) u)
    (hM : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.kMaior Dd s c s') u) ≤ ρM * norma2 (fun s => O.medM s.1) u)
    (u : O.SM Dd B → ℂ) :
    norma2 (fun s => O.medM s.1) (opK (fun s c s' => O.transM bwMedio Dd s.1 c s'.1) u) ≤
      3 * (ρL + ρR + ρM) * norma2 (fun s => O.medM s.1) u := by
  have hm : ∀ s : O.SM Dd B, 0 ≤ O.medM s.1 := fun s => (medM_pos HS hV s).le
  have hsplit : ∀ s, opK (fun s c s' => O.transM bwMedio Dd s.1 c s'.1) u s =
      ∑ j : Fin 3, ![opK (fun s c s' => O.kLimpo Dd s c s') u s,
        opK (fun s c s' => O.kBruto Dd s c s') u s,
        -(opK (fun s c s' => O.kMaior Dd s c s') u s)] j := by
    intro s
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    apply opK_add3
    intro s c s'
    rw [transM_limpo_ligado, ligado_eq H]
    ring
  unfold norma2
  simp_rw [hsplit]
  have hcs := norma2_soma_le (fun s : O.SM Dd B => O.medM s.1) hm (Finset.univ : Finset (Fin 3))
    (fun j s => ![opK (fun s c s' => O.kLimpo Dd s c s') u s,
        opK (fun s c s' => O.kBruto Dd s c s') u s,
        -(opK (fun s c s' => O.kMaior Dd s c s') u s)] j)
  refine hcs.trans ?_
  rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, norm_neg]
  have h1 := hL u
  have h2 := hR u
  have h3 := hM u
  unfold norma2 at h1 h2 h3
  push_cast
  nlinarith [h1, h2, h3]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.ligado_eq
#print axioms H1Lichtman.DadosOp.hK_de_partes
