/-
# O momento com memória de Lichtman (11.6) e a sua cota pelo posto de colisão   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" / "continue até terminar". Instancia o teorema abstrato
  `cota_colisao` (H13ColisaoFinal) com o processo com memória de H13Memoria: o espaço de estados, os
  endereços de nascimento (iniciais e por aresta), as distinções dentro de cada operação e os vetores das
  pontas. Resultado: o momento médio com nascimentos distintos fica limitado pelas normas das arestas.

DEFINIÇÕES
  univPR, memorias B, estadosM D B, SM D B : pares (primo, reta), memórias com ≤ B pares e o tipo dos
                   estados (v na caixa B_D, primitivo; tuplas em Tup(nA+1); memória consistente: pendentes
                   fora das tuplas e uma só reta por primo, consist).
  K0 = k·(nA+1); endereços Fin((N+1)·K0) = operação o ∈ {0,…,N} × posição (i, j) (`posE`); opE a = a div K0.
  vIni a s       = o primo inicial na posição (i, j);  vAr a s c s' = o primo que chega no intervalo i se
                   j = 0 e ele não estava pendente (nascimento), senão none.
  Qv             = 1 + o maior primo dos intervalos.
  momento bw D B N v₀ = Σ_{histórias} ini·∏ transM·fim·[nascimentos distintos]  (Lichtman (11.6)).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `opE_le`, `opE_mono`, `posE_inj` : estrutura cronológica dos endereços.
  * `vIni_lt`, `vAr_lt` : valores < Qv;  `distI`, `distA` : endereços distintos da mesma operação nunca
    têm o mesmo valor (tuplas injetivas, intervalos disjuntos).
  * `medM_pos`, `nuP_le_wP`, `soma_nu_Tup` : medida positiva; Σ_{t ∈ Tup} ∏ν(t) ≤ 1.
  * `ini_medio_eq`, `soma_ini_le` : com o peso médio, ini = ∏ν nas tuplas da base e Σ ini ≤ 1.
  * `momento_medio_le` : se ‖E‖ ≤ ρ (norma assinada da aresta média), ‖E·χ‖ ≤ ρc para |χ| ≤ 1, e as
    linhas absolutas com valores prescritos são ≤ R·Δ^{|A|} (A ⊆ endereços de uma mesma aresta), então,
    para 2r₀ ≤ N e n = (N+1)·K0,
        ‖momento bwMedio‖ ≤ Σ_{r<r₀} 3n^{2r}·ρc^{2r}·ρ^{N−2r} + Σ_{r₀≤r≤n} 3n^{2r}·R^N·Δ^r.

HIPÓTESES (não provadas aqui)
  * `HipSup O` (intervalos disjuntos, J ≠ ∅), V_i > 0.
  * hK, hKc, hAr : as cotas das arestas (hipóteses próprias, provadas em arquivos seguintes).

DE ONDE VÊM AS HIPÓTESES
  * HipSup: Lichtman (3.1), (6.1).  hK: Lichtman (11.11)–(11.15) (aresta limpa e ligadas); hKc, hAr:
    Lichtman (11.8) e (11.17) (contagens cruas).
-/
import H13ColisaoFinal
import H13Memoria
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable (O : DadosOp)

/-! ## 1. O espaço de estados com memória -/

/-- Os pares (primo, reta) possíveis. -/
noncomputable def univPR : Finset (ℕ × ℕ) :=
  (O.J.biUnion (fun i => Pint O.α O.x i)).biUnion
    (fun p => (Finset.range (p + 1)).image (fun ℓ => (p, ℓ)))

/-- As memórias com no máximo `B` pares. -/
noncomputable def memorias (B : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (O.univPR.powerset).filter (fun P => P.card ≤ B)

/-- Estado consistente: os primos pendentes não estão ativos e cada um tem uma só reta. -/
def consist (σ : O.EstM) : Prop :=
  (∀ q ∈ σ.2.2, ∀ i j, q.1 ≠ σ.2.1 i j) ∧ (∀ q ∈ σ.2.2, ∀ q' ∈ σ.2.2, q.1 = q'.1 → q = q')

open Classical in
/-- Os estados com memória de escala `Dd`. -/
noncomputable def estadosM (Dd : ℝ) (B : ℕ) : Finset O.EstM :=
  ((Finset.Icc ⌈Dd * O.Y * O.M⌉₊ ⌊16 * Dd * O.Y * O.M⌋₊ ×ˢ Finset.Icc ⌈O.N⌉₊ ⌊2 * O.N⌋₊) ×ˢ
    (O.Tup (O.nA + 1) ×ˢ O.memorias B)).filter (fun σ => Nat.Coprime σ.1.1 σ.1.2 ∧ O.consist σ)

/-- O tipo dos estados. -/
abbrev SM (Dd : ℝ) (B : ℕ) := {σ : O.EstM // σ ∈ O.estadosM Dd B}

/-! ## 2. Os endereços de nascimento -/

/-- Número de posições por operação. -/
def K0 : ℕ := O.J.card * (O.nA + 1)

/-- A posição `(i, j)` de um índice de posição. -/
noncomputable def posEq : O.J × Fin (O.nA + 1) ≃ Fin O.K0 :=
  (Equiv.prodCongr O.J.equivFin (Equiv.refl _)).trans finProdFinEquiv

/-- A operação de um endereço. -/
def opE (N : ℕ) (a : Fin ((N + 1) * O.K0)) : ℕ := (a : ℕ) / O.K0

/-- A posição de um endereço. -/
noncomputable def posE (N : ℕ) (a : Fin ((N + 1) * O.K0)) : O.J × Fin (O.nA + 1) :=
  O.posEq.symm ⟨(a : ℕ) % O.K0, Nat.mod_lt _ (by
    have h2 : 0 < (N + 1) * O.K0 := lt_of_le_of_lt (Nat.zero_le _) a.2
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at h2))⟩

/-- O valor de um endereço inicial. -/
noncomputable def vIni (Dd : ℝ) (B N : ℕ) (a : Fin ((N + 1) * O.K0)) (s : O.SM Dd B) : Option ℕ :=
  some (s.1.2.1 (O.posE N a).1 (O.posE N a).2)

open Classical in
/-- O valor de um endereço de aresta: o primo que chega no intervalo `i`, se for nascimento. -/
noncomputable def vAr (Dd : ℝ) (B N : ℕ) (a : Fin ((N + 1) * O.K0)) (s : O.SM Dd B) (c : O.Escolha)
    (s' : O.SM Dd B) : Option ℕ :=
  if (O.posE N a).2 = 0 then
    (if ∃ ℓ, (s'.1.2.1 (O.posE N a).1 (c.1 (O.posE N a).1), ℓ) ∈ s.1.2.2 then none
      else some (s'.1.2.1 (O.posE N a).1 (c.1 (O.posE N a).1)))
  else none

variable {O}

/-! ## 3. Propriedades dos endereços -/

theorem opE_le (N : ℕ) (a : Fin ((N + 1) * O.K0)) : O.opE N a ≤ N := by
  unfold opE
  have h2 : (a : ℕ) < (N + 1) * O.K0 := a.2
  generalize (a : ℕ) = x at h2 ⊢
  rcases Nat.eq_zero_or_pos O.K0 with h0 | h0
  · rw [h0, Nat.div_zero]; omega
  · have : x / O.K0 < N + 1 := by
      rw [Nat.div_lt_iff_lt_mul h0]; linarith
    omega

theorem opE_mono (N : ℕ) (a b : Fin ((N + 1) * O.K0)) (h : b < a) : O.opE N b ≤ O.opE N a :=
  Nat.div_le_div_right (le_of_lt h)

/-- Dois endereços distintos da mesma operação têm posições distintas. -/
theorem posE_inj (N : ℕ) {a b : Fin ((N + 1) * O.K0)} (hab : a ≠ b) (hop : O.opE N a = O.opE N b) :
    O.posE N a ≠ O.posE N b := by
  intro h
  apply hab
  unfold posE at h
  have h2 := O.posEq.symm.injective h
  have h3 : (a : ℕ) % O.K0 = (b : ℕ) % O.K0 := congrArg Fin.val h2
  unfold opE at hop
  apply Fin.ext
  rw [← Nat.div_add_mod (a : ℕ) O.K0, ← Nat.div_add_mod (b : ℕ) O.K0, hop, h3]

end DadosOp


namespace DadosOp

variable {O : DadosOp}

/-! ## 4. Valores limitados e distinção dentro de cada operação -/

variable (O) in
/-- Uma cota para os primos dos intervalos. -/
noncomputable def Qv : ℕ := (O.J.biUnion (fun i => Pint O.α O.x i)).sup id + 1

theorem lt_Qv {i : ℕ} (hi : i ∈ O.J) {p : ℕ} (hp : p ∈ Pint O.α O.x i) : p < O.Qv := by
  unfold Qv
  have : p ≤ (O.J.biUnion (fun i => Pint O.α O.x i)).sup id :=
    Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, hi, hp⟩)
  omega

theorem mem_SM {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) :
    s.1.2.1 ∈ O.Tup (O.nA + 1) ∧ s.1.2.2 ∈ O.memorias B ∧ Nat.Coprime s.1.1.1 s.1.1.2 := by
  have h := s.2
  unfold estadosM at h
  simp only [Finset.mem_filter, Finset.mem_product] at h
  exact ⟨h.1.2.1, h.1.2.2, h.2.1⟩

theorem consist_SM {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) : O.consist s.1 := by
  have h := s.2
  unfold estadosM at h
  simp only [Finset.mem_filter, Finset.mem_product] at h
  exact h.2.2

theorem tup_mem {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (i : O.J) (j : Fin (O.nA + 1)) :
    s.1.2.1 i j ∈ Pint O.α O.x i :=
  ((mem_Tup.mp (mem_SM s).1) i).1 j

theorem vIni_lt {Dd : ℝ} {B N : ℕ} (a : Fin ((N + 1) * O.K0)) (s : O.SM Dd B) (p : ℕ)
    (h : O.vIni Dd B N a s = some p) : p < O.Qv := by
  unfold vIni at h
  simp only [Option.some.injEq] at h
  rw [← h]
  exact lt_Qv (O.posE N a).1.2 (tup_mem s _ _)

theorem vAr_lt {Dd : ℝ} {B N : ℕ} (a : Fin ((N + 1) * O.K0)) (s : O.SM Dd B) (c : O.Escolha)
    (s' : O.SM Dd B) (p : ℕ) (h : O.vAr Dd B N a s c s' = some p) : p < O.Qv := by
  unfold vAr at h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq] at h
  rw [← h]
  exact lt_Qv (O.posE N a).1.2 (tup_mem s' _ _)

theorem distI (HS : O.HipSup) {Dd : ℝ} {B N : ℕ} (a b : Fin ((N + 1) * O.K0)) (hab : a ≠ b)
    (ha : O.opE N a = 0) (hb : O.opE N b = 0) (s : O.SM Dd B) (p : ℕ)
    (h1 : O.vIni Dd B N a s = some p) : O.vIni Dd B N b s ≠ some p := by
  intro h2
  have hpos := posE_inj N hab (by rw [ha, hb])
  unfold vIni at h1 h2
  simp only [Option.some.injEq] at h1 h2
  set pa := O.posE N a
  set pb := O.posE N b
  by_cases hi : pa.1 = pb.1
  · have hinj := ((mem_Tup.mp (mem_SM s).1) pa.1).2
    have : pa.2 = pb.2 := by
      apply hinj
      rw [h1, hi, h2]
    exact hpos (Prod.ext hi this)
  · have hd := Pint_disjoint (α := O.α) HS.hx (HS.hJ1 pa.1 pa.1.2) (HS.hJ1 pb.1 pb.1.2)
      (fun e => hi (Subtype.ext e))
    have m1 := tup_mem s pa.1 pa.2
    have m2 := tup_mem s pb.1 pb.2
    rw [h1] at m1
    rw [h2] at m2
    exact Finset.disjoint_left.mp hd m1 m2

theorem distA (HS : O.HipSup) {Dd : ℝ} {B N : ℕ} (a b : Fin ((N + 1) * O.K0)) (hab : a ≠ b)
    (hop : O.opE N a = O.opE N b) (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) (p : ℕ)
    (h1 : O.vAr Dd B N a s c s' = some p) : O.vAr Dd B N b s c s' ≠ some p := by
  intro h2
  have hpos := posE_inj N hab hop
  unfold vAr at h1 h2
  split_ifs at h1 with ha0 ha1
  split_ifs at h2 with hb0 hb1
  simp only [Option.some.injEq] at h1 h2
  set pa := O.posE N a
  set pb := O.posE N b
  have hi : pa.1 ≠ pb.1 := by
    intro e
    exact hpos (Prod.ext e (by rw [ha0, hb0]))
  have hd := Pint_disjoint (α := O.α) HS.hx (HS.hJ1 pa.1 pa.1.2) (HS.hJ1 pb.1 pb.1.2)
    (fun e => hi (Subtype.ext e))
  have m1 := tup_mem s' pa.1 (c.1 pa.1)
  have m2 := tup_mem s' pb.1 (c.1 pb.1)
  rw [h1] at m1
  rw [h2] at m2
  exact Finset.disjoint_left.mp hd m1 m2

/-! ## 5. A medida e os vetores das pontas -/

theorem nuP_pos (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {i : ℕ} (hi : i ∈ O.J) {p : ℕ}
    (hp : p ∈ Pint O.α O.x i) : 0 < O.nuP p := by
  have hdisj : ∀ i ∈ O.J, ∀ i' ∈ O.J, i ≠ i' → Disjoint (Pint O.α O.x i) (Pint O.α O.x i') :=
    fun i hi i' hi' h => Pint_disjoint HS.hx (HS.hJ1 i hi) (HS.hJ1 i' hi') h
  rw [nuP_eq hdisj hi hp]
  have := hV i hi
  positivity

theorem medM_pos (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) :
    0 < O.medM s.1 := by
  unfold medM
  apply mul_pos
  · exact Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ =>
      nuP_pos HS hV i.2 (tup_mem s i j)))
  · apply Finset.prod_pos
    intro q hq
    have hP := (mem_SM s).2.1
    unfold memorias at hP
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
    have hq' := hsub hq
    unfold univPR at hq'
    obtain ⟨p, hp, hq2⟩ := Finset.mem_biUnion.mp hq'
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨ℓ, _, hℓ⟩ := Finset.mem_image.mp hq2
    rw [← hℓ]
    exact nuP_pos HS hV hi hpi

theorem nuP_le_wP (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {i : ℕ} (hi : i ∈ O.J) {p : ℕ}
    (hp : p ∈ Pint O.α O.x i) : O.nuP p ≤ O.wP i p := by
  have hdisj : ∀ i ∈ O.J, ∀ i' ∈ O.J, i ≠ i' → Disjoint (Pint O.α O.x i) (Pint O.α O.x i') :=
    fun i hi i' hi' h => Pint_disjoint HS.hx (HS.hJ1 i hi) (HS.hJ1 i' hi') h
  rw [nuP_eq hdisj hi hp]
  unfold wP
  have hV0 := hV i hi
  have hp0 : (0 : ℝ) < p := by
    have := (Finset.mem_filter.mp hp).2.2
    have := Real.exp_pos (lam O.α O.x i)
    linarith
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- `Σ_{t ∈ Tup} ∏ ν(t) ≤ 1`. -/
theorem soma_nu_Tup (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) :
    ∑ t ∈ O.Tup (O.nA + 1), ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (t i j) ≤ 1 := by
  calc ∑ t ∈ O.Tup (O.nA + 1), ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (t i j)
      ≤ ∑ t ∈ O.Tup (O.nA + 1), ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.wP i (t i j) := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        apply Finset.prod_le_prod₀
        · intro i _
          exact Finset.prod_nonneg (fun j _ => nuP_nonneg hV _)
        · intro i _
          apply Finset.prod_le_prod₀
          · intro j _; exact nuP_nonneg hV _
          · intro j _
            exact nuP_le_wP HS hV i.2 (((mem_Tup.mp ht) i).1 j)
    _ = ∑ t ∈ O.Tup (O.nA + 1), 1 / (O.V ^ (O.nA + 1) * (prodTup t : ℝ)) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        exact prod_wP_n t
    _ ≤ 1 := massa_Tup_le hV (O.nA + 1)

end DadosOp


namespace DadosOp

variable {O : DadosOp}

/-! ## 6. Os vetores das pontas com o peso médio -/

theorem ini_medio_eq (HS : O.HipSup) {Dd : ℝ} {B : ℕ} (v₀ : ℕ × ℕ) (s : O.SM Dd B) :
    O.ini bwMedio v₀ s.1 =
      if s.1.1 = v₀ ∧ s.1.2.2 = ∅ then ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (s.1.2.1 i j) else 0 := by
  have hdisj : ∀ i ∈ O.J, ∀ i' ∈ O.J, i ≠ i' → Disjoint (Pint O.α O.x i) (Pint O.α O.x i') :=
    fun i hi i' hi' h => Pint_disjoint HS.hx (HS.hJ1 i hi) (HS.hJ1 i' hi') h
  unfold ini
  split_ifs with h
  · refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
    rw [nuP_eq hdisj i.2 (tup_mem s i j)]
    unfold bwMedio
    field_simp
  · rfl

theorem medM_vazio {s : O.EstM} (h : s.2.2 = ∅) :
    O.medM s = ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (s.2.1 i j) := by
  unfold medM; rw [h, Finset.prod_empty, mul_one]

open Classical in
/-- A soma dos pesos iniciais: `≤ 1`. -/
theorem soma_ini_le (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B : ℕ} (v₀ : ℕ × ℕ) :
    ∑ s : O.SM Dd B, (if s.1.1 = v₀ ∧ s.1.2.2 = ∅ then
      ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (s.1.2.1 i j) else 0) ≤ 1 := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun s : O.SM Dd B => s.1.2.1)
      (Finset.univ.filter (fun s : O.SM Dd B => s.1.1 = v₀ ∧ s.1.2.2 = ∅) : Set (O.SM Dd B)) := by
    intro s hs s' hs' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
    apply Subtype.ext
    exact Prod.ext (hs.1.trans hs'.1.symm) (Prod.ext h (hs.2.trans hs'.2.symm))
  rw [← Finset.sum_image (f := fun t => ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (t i j)) hinj]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (soma_nu_Tup HS hV)
  · intro t ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    exact (mem_SM s).1
  · intro t _ _
    exact Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => nuP_nonneg hV _))

/-! ## 7. O momento e a sua cota -/

variable (O) in
/-- **O momento com memória** (Lichtman (11.6)), com nascimentos distintos e peso de nascimento `bw`. -/
noncomputable def momento (bw : ℕ → ℕ × ℕ → ℝ) (Dd : ℝ) (B N : ℕ) (v₀ : ℕ × ℕ) : ℂ :=
  ∑ f : Fin (N + 1) → O.SM Dd B, ∑ g : Fin N → O.Escolha,
    pesoH (fun s => ((O.ini bw v₀ s.1 : ℝ) : ℂ)) (fun _ s c s' => O.transM bw Dd s.1 c s'.1)
      (fun s => ((O.fim v₀ s.1 : ℝ) : ℂ)) f g *
      (if distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) f g) then 1 else 0)

/-- **Cota do momento médio** a partir das cotas das arestas (posto de colisão). -/
theorem momento_medio_le (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B N : ℕ}
    (v₀ : ℕ × ℕ) {ρ ρc Rr Δ : ℝ} (hρ : 0 ≤ ρ) (hρc : ρ ≤ ρc) (hΔ : 0 ≤ Δ) (hR : 0 ≤ Rr)
    (hK : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.transM bwMedio Dd s.1 c s'.1) u)
        ≤ ρ ^ 2 * norma2 (fun s => O.medM s.1) u)
    (hKc : ∀ (χ : O.SM Dd B → O.Escolha → O.SM Dd B → ℂ), (∀ s c s', ‖χ s c s'‖ ≤ 1) →
      ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
        (opK (fun s c s' => O.transM bwMedio Dd s.1 c s'.1 * χ s c s') u)
          ≤ ρc ^ 2 * norma2 (fun s => O.medM s.1) u)
    (hAr : ∀ (s : O.SM Dd B) (e : ℕ) (A : Finset (Fin ((N + 1) * O.K0)))
      (q : Fin ((N + 1) * O.K0) → ℕ), (∀ a ∈ A, O.opE N a = e + 1) →
      ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transM bwMedio Dd s.1 c s'.1‖ *
        ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0) ≤ Rr * Δ ^ A.card)
    (r₀ : ℕ) (hr₀ : 2 * r₀ ≤ N) :
    ‖O.momento bwMedio Dd B N v₀‖
      ≤ ∑ r ∈ Finset.range r₀, 3 * (((N + 1) * O.K0 : ℕ) : ℝ) ^ (2 * r) * (1 * (ρc ^ (2 * r) * ρ ^ (N - 2 * r)))
        + ∑ r ∈ Finset.Icc r₀ ((N + 1) * O.K0),
            3 * (((N + 1) * O.K0 : ℕ) : ℝ) ^ (2 * r) * (1 * Rr ^ N * Δ ^ r * 1) := by
  classical
  have hK0 : 1 ≤ O.K0 := by
    unfold K0
    have : 1 ≤ O.J.card := Finset.card_pos.mpr HS.hJne
    nlinarith
  have hn : 1 ≤ (N + 1) * O.K0 := by nlinarith
  have hQ : 0 < O.Qv := by unfold Qv; omega
  -- os vetores das pontas
  have hini : ∀ s : O.SM Dd B, (O.ini bwMedio v₀ s.1 : ℝ) =
      if s.1.1 = v₀ ∧ s.1.2.2 = ∅ then ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (s.1.2.1 i j) else 0 :=
    fun s => ini_medio_eq HS v₀ s
  have hX := soma_ini_le HS hV (Dd := Dd) (B := B) v₀
  set X := ∑ s : O.SM Dd B, (if s.1.1 = v₀ ∧ s.1.2.2 = ∅ then
      ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (s.1.2.1 i j) else 0) with hXdef
  have hX0 : 0 ≤ X := Finset.sum_nonneg (fun s _ => by
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => nuP_nonneg hV _))
    · exact le_rfl)
  have hG0 : ∑ s : O.SM Dd B, ‖((O.ini bwMedio v₀ s.1 : ℝ) : ℂ)‖ ≤ 1 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun s _ => ?_))) hX
    rw [Complex.norm_real, Real.norm_eq_abs, hini s]
    split_ifs
    · exact abs_of_nonneg (Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ =>
        nuP_nonneg hV _)))
    · simp
  have hgN : ∀ s : O.SM Dd B, ‖((O.fim v₀ s.1 : ℝ) : ℂ)‖ ≤ 1 := by
    intro s
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold fim; split_ifs <;> simp
  have hGs : Real.sqrt ((∑ s : O.SM Dd B, ‖((O.ini bwMedio v₀ s.1 : ℝ) : ℂ)‖ ^ 2 / O.medM s.1) *
      norma2 (fun s : O.SM Dd B => O.medM s.1) (fun s => ((O.fim v₀ s.1 : ℝ) : ℂ))) ≤ 1 := by
    have e1 : ∑ s : O.SM Dd B, ‖((O.ini bwMedio v₀ s.1 : ℝ) : ℂ)‖ ^ 2 / O.medM s.1 = X := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hini s]
      split_ifs with h
      · rw [← medM_vazio h.2]
        have := medM_pos HS hV s
        field_simp
      · simp
    have e2 : norma2 (fun s : O.SM Dd B => O.medM s.1) (fun s => ((O.fim v₀ s.1 : ℝ) : ℂ)) = X := by
      unfold norma2
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold fim
      split_ifs with h
      · simp only [abs_one, one_pow, mul_one]; exact medM_vazio h.2
      · simp
    rw [e1, e2, Real.sqrt_mul_self hX0]
    exact hX
  have hmain := cota_colisao (σ := O.SM Dd B) (Ch := O.Escolha) hQ hn (O.opE N) (opE_le N)
    (opE_mono N) (O.vIni Dd B N) (O.vAr Dd B N) vIni_lt vAr_lt (distI HS)
    (fun a b hab hop _ s c s' p h => distA HS a b hab hop s c s' p h)
    (fun s => ((O.ini bwMedio v₀ s.1 : ℝ) : ℂ)) (fun _ s c s' => O.transM bwMedio Dd s.1 c s'.1)
    (fun s => ((O.fim v₀ s.1 : ℝ) : ℂ)) (medM_pos HS hV) hρ hρc (fun _ u => hK u)
    (fun _ χ hχ u => hKc χ hχ u) zero_le_one hgN hG0 hΔ hR
    (fun e s A q hA => hAr s e A q hA) r₀ hr₀
  unfold momento
  refine hmain.trans (add_le_add ?_ le_rfl)
  refine Finset.sum_le_sum (fun r _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right hGs
  have := pow_nonneg (hρ.trans hρc) (2 * r)
  have := pow_nonneg hρ (N - 2 * r)
  positivity

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.momento_medio_le
