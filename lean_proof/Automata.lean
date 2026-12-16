import Core

set_option autoImplicit false
set_option linter.deprecated false

/-! ## NFAs, node certificates, parity-projected product semantics -/

structure NFA where
  n : Nat
  start : Nat
  accept : Array Bool
  trans : Array (List (Nat × Nat))
  deriving Inhabited

inductive Node where
  | leaf (comp : Nat) (visMask : Nat) (nfa : NFA)
  | node (region : List Nat) (visMask : Nat) (left right : Node)
      (nfa : NFA) (pairs : Array Nat) (dense : Array Nat)
      (rel : Array (List Nat))
  deriving Inhabited

def NFA.edge (a : NFA) (q l t : Nat) : Prop :=
  (l, t) ∈ a.trans.getD q []

def NFA.acceptAt (a : NFA) (q : Nat) : Bool :=
  a.accept.getD q false

def NFA.WellFormed (a : NFA) : Prop :=
  a.start < a.n ∧ a.accept.size = a.n ∧ a.trans.size = a.n ∧
  (∀ q, q < a.n → ∀ e ∈ a.trans.getD q [], e.2 < a.n)

inductive Path (a : NFA) : Nat → List Nat → Nat → Prop where
  | nil (q : Nat) : Path a q [] q
  | cons {q l r s : Nat} {w : List Nat} :
      a.edge q l r → Path a r w s → Path a q (l :: w) s

def NFA.Accepts (a : NFA) (w : List Nat) : Prop :=
  ∃ q, Path a a.start w q ∧ a.acceptAt q = true

theorem Path.append {a : NFA} {q1 q2 q3 : Nat} {w1 w2 : List Nat}
    (h1 : Path a q1 w1 q2) (h2 : Path a q2 w2 q3) : Path a q1 (w1 ++ w2) q3 := by
  induction h1 with
  | nil => exact h2
  | cons he _ ih => exact Path.cons he (ih h2)

theorem NFA.wellFormed_path_bounds {a : NFA} (hwf : a.WellFormed)
    {q r : Nat} {w : List Nat} (hp : Path a q w r) (hq : q < a.n) : r < a.n := by
  induction hp with
  | nil => exact hq
  | cons he _ ih =>
      apply ih
      exact hwf.2.2.2 _ hq _ he

def Node.region : Node → List Nat
  | .leaf c _ _ => [c]
  | .node r _ _ _ _ _ _ _ => r

def Node.visMask : Node → Nat
  | .leaf _ m _ => m
  | .node _ m _ _ _ _ _ _ => m

def Node.nfa : Node → NFA
  | .leaf _ _ a => a
  | .node _ _ _ _ a _ _ _ => a

def HIDDEN : Nat := 1000

def bitSet (x i : Nat) : Bool :=
  ((x >>> i) &&& 1) == 1

/-- Label membership in the visible boundary alphabet of a node. -/
def nodeVis (m : MergedData) (node : Node) (l : Nat) : Bool :=
  l < 2 * m.M && bitSet node.visMask l

/-- Whether event `(a,p)` affects at least one component of `region`. -/
def eventAffectsRegion (m : MergedData) (p a : Nat) (region : List Nat) : Bool :=
  (a :: m.out p a).any (fun c => region.contains c)

/-- Visibility condition for event `(a,p)` relative to `region` (syntactic). -/
def eventVisibleBool (m : MergedData) (p a : Nat) (region : List Nat) : Bool :=
  (a :: m.out p a).any (fun c => region.contains c) &&
  (a :: m.out p a).any (fun c => !(region.contains c))

/-- Enumerate raw synchronous/private product edges of two child NFAs. -/
def rawProdEdges (m : MergedData) (L R : Node) (qL qR : Nat) :
    List (Nat × Nat × Nat) :=
  let rowL := L.nfa.trans.getD qL []
  let rowR := R.nfa.trans.getD qR []
  rowL.flatMap (fun eL =>
      let l := eL.1; let tL := eL.2
      if l ≥ HIDDEN then [(l, tL, qR)]
      else if nodeVis m R l then
        rowR.filterMap (fun eR =>
          if eR.1 == l then some (l, tL, eR.2) else none)
      else [(l, tL, qR)]) ++
  rowR.flatMap (fun eR =>
      let l := eR.1; let tR := eR.2
      if l ≥ HIDDEN then [(l, qL, tR)]
      else if nodeVis m L l then []
      else [(l, qL, tR)])

def rawProdEdge (m : MergedData) (L R : Node) (qL qR : Nat)
    (e : Nat × Nat × Nat) : Prop :=
  e ∈ rawProdEdges m L R qL qR

def projectLabel (visP : Nat → Bool) (l : Nat) : Nat :=
  if l ≥ HIDDEN then l
  else if visP l then l
  else HIDDEN + l % 2

def projectLabelMask (m : MergedData) (parentMask : Nat) (l : Nat) : Nat :=
  if l ≥ HIDDEN then l
  else if (l < 2 * m.M && bitSet parentMask l) then l
  else HIDDEN + l % 2

def rawProjEdgesMask (m : MergedData) (parentMask : Nat) (L R : Node) (qL qR : Nat) :
    List (Nat × Nat × Nat) :=
  (rawProdEdges m L R qL qR).map (fun e =>
    (projectLabelMask m parentMask e.1, e.2.1, e.2.2))

/-- Projected product edges for an internal node with parent visibility. -/
def rawProjEdges (m : MergedData) (P L R : Node) (qL qR : Nat) :
    List (Nat × Nat × Nat) :=
  rawProjEdgesMask m P.visMask L R qL qR

def rawProjEdge (m : MergedData) (P L R : Node) (qL qR : Nat)
    (lab tL tR : Nat) : Prop :=
  (lab, tL, tR) ∈ rawProjEdges m P L R qL qR

/-- Projection of a concrete event label to a node's abstract label. -/
def eventLabel (m : MergedData) (node : Node) (a p : Nat) : Nat :=
  if nodeVis m node (2 * a + p) then 2 * a + p else HIDDEN + p

/-- Trace of concrete merged actions at a node, starting at parity `p`. -/
def traceNode (m : MergedData) (node : Node) : Nat → List Nat → List Nat
  | _, [] => []
  | p, a :: as =>
      let rest := traceNode m node (p ^^^ 1) as
      if eventAffectsRegion m p a node.region then
        eventLabel m node a p :: rest
      else rest

def getBit (words : Array Nat) (i : Nat) : Bool :=
  let word := words.getD (i / 64) 0
  bitSet word (i % 64)

def rootStateId (nR qL qR pe : Nat) : Nat :=
  ((qL * nR + qR) * 2) + pe

def rootRequiredWords (nL nR : Nat) : Nat :=
  (nL * nR * 2 + 63) / 64

def labelForMask (m : MergedData) (mask : Nat) (a p : Nat) : Nat :=
  if (2 * a + p < 2 * m.M && bitSet mask (2 * a + p))
  then 2 * a + p else HIDDEN + p

theorem eventLabel_eq_labelForMask (m : MergedData) (node : Node) (a p : Nat) :
    eventLabel m node a p = labelForMask m node.visMask a p := by
  rfl

/-- Visibility mask agrees with the boundary-event table for all actual events. -/
def VisMaskValid (m : MergedData) (region : List Nat) (mask : Nat) : Prop :=
  ∀ a, a < m.M → ∀ p, (p = 0 ∨ p = 1) →
    bitSet mask (2 * a + p) = eventVisibleBool m p a region

def PairTableValid (pairs dense : Array Nat) (nL nR : Nat) : Prop :=
  (∀ i, i < pairs.size →
      let code := pairs.getD i 0
      let qL := code / nR
      let qR := code % nR
      qL < nL ∧ qR < nR ∧ dense.getD code 0 = i + 1) ∧
  (∀ code, code < nL * nR →
      let v := dense.getD code 0
      v ≠ 0 → ∃ j, j < pairs.size ∧ pairs.getD j 0 = code ∧ v = j + 1)

def RelTableValid (lv : LevelData) (m : MergedData) (parent left right : Node)
    (pairs dense : Array Nat) (rel : Array (List Nat)) : Prop :=
  let nL := left.nfa.n
  let nR := right.nfa.n
  rel.size = pairs.size ∧
  PairTableValid pairs dense nL nR ∧
  (let sc := left.nfa.start * nR + right.nfa.start
   let v := dense.getD sc 0
   v ≠ 0 ∧ v - 1 < pairs.size ∧ pairs.getD (v - 1) 0 = sc ∧
   parent.nfa.start ∈ rel.getD (v - 1) []) ∧
  (∀ i, i < pairs.size →
      let code := pairs.getD i 0
      let qL := code / nR
      let qR := code % nR
      let ri := rel.getD i []
      let acc := left.nfa.acceptAt qL && right.nfa.acceptAt qR
      qL < nL ∧ qR < nR ∧
      (acc = true → ri ≠ [] ∧ ∀ q, q ∈ ri → parent.nfa.acceptAt q = true) ∧
      (ri = [] → acc = false ∧
          ∀ e, e ∈ rawProjEdgesMask m parent.visMask left right qL qR →
            let v := dense.getD (e.2.1 * nR + e.2.2) 0
            let j := v - 1
            v ≠ 0 ∧ j < pairs.size ∧
              pairs.getD j 0 = e.2.1 * nR + e.2.2 ∧ rel.getD j [] = []) ∧
      (∀ e, e ∈ rawProjEdgesMask m parent.visMask left right qL qR →
          let v := dense.getD (e.2.1 * nR + e.2.2) 0
          let j := v - 1
          v ≠ 0 ∧ j < pairs.size ∧
            pairs.getD j 0 = e.2.1 * nR + e.2.2 ∧
            (rel.getD j [] ≠ [] →
              ∀ pst, pst ∈ ri →
                ∃ pnext, pnext ∈ rel.getD j [] ∧ parent.nfa.edge pst e.1 pnext)))

/-- Semantic validity of a node certificate. -/
def ValidNode (lv : LevelData) (m : MergedData) : Node → Prop
  | .leaf comp mask nfa =>
      comp < m.M ∧
      VisMaskValid m [comp] mask ∧
      nfa.WellFormed ∧
      nfa.start = lv.initAt (m.canonAt comp) ∧
      nfa.start ≤ 2 ∧
      nfa.acceptAt (lv.target 0 (m.canonAt comp)) = true ∧
      lv.target 0 (m.canonAt comp) ≤ 2 ∧
      (∀ a, a < m.M → ∀ p, (p = 0 ∨ p = 1) → ∀ s, s < 3 →
        (a = comp →
          (s ≠ 0 → nfa.edge s (labelForMask m mask a p) (s - 1))) ∧
        (a ≠ comp → comp ∈ m.out p a →
          nfa.edge s (labelForMask m mask a p) (min 2 (s + 1))))
  | .node region mask left right nfa pairs dense rel =>
      region.Nodup ∧
      (∀ c, c ∈ region → c < m.M) ∧
      VisMaskValid m region mask ∧
      ValidNode lv m left ∧
      ValidNode lv m right ∧
      (∀ c, c ∈ region ↔ c ∈ left.region ∨ c ∈ right.region) ∧
      (∀ c, c ∈ left.region → c ∉ right.region) ∧
      nfa.WellFormed ∧
      RelTableValid lv m (.node region mask left right nfa pairs dense rel)
        left right pairs dense rel

/-- Top-level certificate consists of two child trees partitioning all components. -/
def ValidTop (lv : LevelData) (m : MergedData) (left right : Node) : Prop :=
  ValidNode lv m left ∧ ValidNode lv m right ∧
  (∀ c, c < m.M ↔ c ∈ left.region ∨ c ∈ right.region) ∧
  (∀ c, c ∈ left.region → c ∉ right.region)

/-! ## Compression simulation via the finite relation certificate -/

theorem div_mod_pair_code {qL qR nR : Nat} (hn : 0 < nR) (hqR : qR < nR) :
    (qL * nR + qR) / nR = qL ∧ (qL * nR + qR) % nR = qR := by
  constructor
  · have h := Nat.mul_add_div hn qL qR
    -- h : (nR*qL + qR)/nR = qL + qR/nR
    rw [Nat.mul_comm] at h
    rw [h, Nat.div_eq_of_lt hqR]
    omega
  · have h := Nat.mul_add_mod nR qL qR
    rw [Nat.mul_comm] at h
    rw [h, Nat.mod_eq_of_lt hqR]

theorem rawProjEdges_targets_bounds {m : MergedData} {pMask : Nat} {L R : Node}
    (hwfL : L.nfa.WellFormed) (hwfR : R.nfa.WellFormed)
    {qL qR lab tL tR : Nat}
    (hqL : qL < L.nfa.n) (hqR : qR < R.nfa.n)
    (he : (lab, tL, tR) ∈ rawProjEdgesMask m pMask L R qL qR) :
    tL < L.nfa.n ∧ tR < R.nfa.n := by
  unfold rawProjEdgesMask at he
  rcases List.mem_map.mp he with ⟨e, hraw, heq⟩
  have hT1 : e.2.1 = tL := by
    have := congrArg (fun x : Nat × Nat × Nat => x.2.1) heq
    simpa using this
  have hT2 : e.2.2 = tR := by
    have := congrArg (fun x : Nat × Nat × Nat => x.2.2) heq
    simpa using this
  unfold rawProdEdges at hraw
  rw [List.mem_append] at hraw
  rcases hraw with hrawL | hrawR
  · rcases List.mem_flatMap.mp hrawL with ⟨eL, heL, hmem⟩
    simp only at hmem
    have heLtarget : eL.2 < L.nfa.n := hwfL.2.2.2 qL hqL eL heL
    by_cases hhid : eL.1 ≥ HIDDEN
    · rw [if_pos hhid] at hmem
      rw [List.mem_singleton] at hmem
      have he1 : e = (eL.1, eL.2, qR) := hmem
      subst he1
      change eL.2 = tL at hT1
      change qR = tR at hT2
      exact ⟨hT1 ▸ heLtarget, hT2 ▸ hqR⟩
    · rw [if_neg hhid] at hmem
      by_cases hshared : nodeVis m R eL.1 = true
      · rw [if_pos hshared] at hmem
        rcases List.mem_filterMap.mp hmem with ⟨eR, heR, hsome⟩
        have heRtarget : eR.2 < R.nfa.n := hwfR.2.2.2 qR hqR eR heR
        by_cases heqLab : eR.1 = eL.1
        · simp [heqLab] at hsome
          have he1 : e = (eL.1, eL.2, eR.2) := hsome.symm
          subst he1
          change eL.2 = tL at hT1
          change eR.2 = tR at hT2
          exact ⟨hT1 ▸ heLtarget, hT2 ▸ heRtarget⟩
        · have hbeq : (eR.1 == eL.1) = false := by
            have : ¬ (eR.1 = eL.1) := heqLab
            simpa using this
          simp [hbeq] at hsome
      · rw [if_neg hshared] at hmem
        rw [List.mem_singleton] at hmem
        have he1 : e = (eL.1, eL.2, qR) := hmem
        subst he1
        change eL.2 = tL at hT1
        change qR = tR at hT2
        exact ⟨hT1 ▸ heLtarget, hT2 ▸ hqR⟩
  · rcases List.mem_flatMap.mp hrawR with ⟨eR, heR, hmem⟩
    simp only at hmem
    have heRtarget : eR.2 < R.nfa.n := hwfR.2.2.2 qR hqR eR heR
    by_cases hhid : eR.1 ≥ HIDDEN
    · rw [if_pos hhid] at hmem
      rw [List.mem_singleton] at hmem
      have he1 : e = (eR.1, qL, eR.2) := hmem
      subst he1
      change qL = tL at hT1
      change eR.2 = tR at hT2
      exact ⟨hT1 ▸ hqL, hT2 ▸ heRtarget⟩
    · rw [if_neg hhid] at hmem
      by_cases hleft : nodeVis m L eR.1 = true
      · rw [if_pos hleft] at hmem
        simp at hmem
      · rw [if_neg hleft] at hmem
        rw [List.mem_singleton] at hmem
        have he1 : e = (eR.1, qL, eR.2) := hmem
        subst he1
        change qL = tL at hT1
        change eR.2 = tR at hT2
        exact ⟨hT1 ▸ hqL, hT2 ▸ heRtarget⟩

inductive RawPath (m : MergedData) (pMask : Nat) (L R : Node) :
    Nat → Nat → List Nat → Nat → Nat → Prop where
  | nil (qL qR : Nat) : RawPath m pMask L R qL qR [] qL qR
  | cons {qL qR tL tR lab sL sR : Nat} {w : List Nat} :
      (lab, tL, tR) ∈ rawProjEdgesMask m pMask L R qL qR →
      RawPath m pMask L R tL tR w sL sR →
      RawPath m pMask L R qL qR (lab :: w) sL sR

theorem rawPath_lift {lv : LevelData} {m : MergedData}
    {parent left right : Node} {pairs dense : Array Nat} {rel : Array (List Nat)}
    (hrel : RelTableValid lv m parent left right pairs dense rel)
    (hwfL : left.nfa.WellFormed) (hwfR : right.nfa.WellFormed)
    {qL qR sL sR : Nat} {w : List Nat}
    (hpath : RawPath m parent.visMask left right qL qR w sL sR)
    (hqL : qL < left.nfa.n) (hqR : qR < right.nfa.n)
    (i : Nat) (hi : i < pairs.size)
    (hcode : pairs.getD i 0 = qL * right.nfa.n + qR)
    (hacc : (left.nfa.acceptAt sL && right.nfa.acceptAt sR) = true) :
    rel.getD i [] ≠ [] ∧
    ∀ pst, pst ∈ rel.getD i [] →
      ∃ qf, parent.nfa.acceptAt qf = true ∧ Path parent.nfa pst w qf := by
  have hrel' := hrel
  unfold RelTableValid at hrel'
  dsimp only at hrel'
  rcases hrel' with ⟨hrelSize, hpairValid, hstartInfo, hperAll⟩
  rcases hpairValid with ⟨hpair1, hpair2⟩
  induction hpath generalizing i with
  | nil qL qR =>
      have hnRpos : 0 < right.nfa.n := by
        have := hwfR.1; omega
      have hdiv := div_mod_pair_code (qL:=qL) (nR:=right.nfa.n) (qR:=qR) hnRpos hqR
      have hcodeDiv : (pairs.getD i 0) / right.nfa.n = qL ∧
          (pairs.getD i 0) % right.nfa.n = qR := by
        rw [hcode]
        exact hdiv
      have hperI := hperAll i hi
      rcases hperI with ⟨_, _, haccCond, hdead, hsimAll⟩
      have hacc' : (left.nfa.acceptAt ((pairs.getD i 0) / right.nfa.n) &&
          right.nfa.acceptAt ((pairs.getD i 0) % right.nfa.n)) = true := by
        rw [hcodeDiv.1, hcodeDiv.2]
        exact hacc
      have hres := haccCond hacc'
      refine ⟨hres.1, ?_⟩
      intro pst hpst
      exact ⟨pst, hres.2 pst hpst, Path.nil pst⟩
  | @cons qL qR tL tR lab w sL sR hedge htail ih =>
      have hnRpos : 0 < right.nfa.n := by
        have := hwfR.1; omega
      have hdiv := div_mod_pair_code (qL:=qL) (nR:=right.nfa.n) (qR:=qR) hnRpos hqR
      have hcodeDiv : (pairs.getD i 0) / right.nfa.n = qL ∧
          (pairs.getD i 0) % right.nfa.n = qR := by
        rw [hcode]
        exact hdiv
      have hperI := hperAll i hi
      rcases hperI with ⟨_, _, haccCond, hdead, hsimAll⟩
      have hbounds := rawProjEdges_targets_bounds hwfL hwfR hqL hqR hedge
      rcases hbounds with ⟨htL, htR⟩
      have hedge' : (lab, tL, tR) ∈
          rawProjEdgesMask m parent.visMask left right
            ((pairs.getD i 0) / right.nfa.n) ((pairs.getD i 0) % right.nfa.n) := by
        rw [hcodeDiv.1, hcodeDiv.2]
        exact hedge
      have hstep := hsimAll (lab, tL, tR) hedge'
      dsimp only at hstep
      rcases hstep with ⟨hvnz, hj, hjCode, hjSim⟩
      let j := dense.getD (tL * right.nfa.n + tR) 0 - 1
      have hj' : j < pairs.size := hj
      have hjCode' : pairs.getD j 0 = tL * right.nfa.n + tR := hjCode
      have hrelJ := ih htL htR j hj' hjCode' hacc
      rcases hrelJ with ⟨hrelJNe, hforallJ⟩
      have hriNe : rel.getD i [] ≠ [] := by
        intro hempty
        have hd := hdead hempty
        rcases hd with ⟨_, hdeadEdges⟩
        have hedead := hdeadEdges (lab, tL, tR) hedge'
        rcases hedead with ⟨_, _, _, hrelEmpty⟩
        exact hrelJNe hrelEmpty
      refine ⟨hriNe, ?_⟩
      intro pst hpst
      have hlift := hjSim hrelJNe pst hpst
      rcases hlift with ⟨pnext, hpnext, hedgeParent⟩
      rcases hforallJ pnext hpnext with ⟨qf, hqacc, hpathTail⟩
      exact ⟨qf, hqacc, Path.cons hedgeParent hpathTail⟩

/-! ## Boolean visibility and affect helpers -/

theorem list_contains_false_iff {l : List Nat} {x : Nat} :
    l.contains x = false ↔ x ∉ l := by
  constructor
  · intro h hm
    have hc : l.contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at h
    exact Bool.noConfusion h
  · intro h
    cases hb : l.contains x with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hb) h

theorem eventAffectsRegion_true {m : MergedData} {p a : Nat} {region : List Nat} :
    eventAffectsRegion m p a region = true ↔
      a ∈ region ∨ ∃ c, c ∈ m.out p a ∧ c ∈ region := by
  unfold eventAffectsRegion
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hcont⟩
    have hcmem : c ∈ region := List.contains_iff_mem.mp hcont
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact Or.inl hcmem
    · exact Or.inr ⟨c, hc', hcmem⟩
  · rintro (h | ⟨c, hc, hcmem⟩)
    · exact ⟨a, by simp, List.contains_iff_mem.mpr h⟩
    · exact ⟨c, by simp [hc], List.contains_iff_mem.mpr hcmem⟩

theorem eventVisibleBool_true {m : MergedData} {p a : Nat} {region : List Nat} :
    eventVisibleBool m p a region = true ↔
      (eventAffectsRegion m p a region = true) ∧
      ∃ c, (c = a ∨ c ∈ m.out p a) ∧ c ∉ region := by
  unfold eventVisibleBool
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hin, hout⟩
    refine ⟨hin, ?_⟩
    rw [List.any_eq_true] at hout
    rcases hout with ⟨c, hc, hnot⟩
    have hfalse : region.contains c = false := by
      cases hb : region.contains c with
      | false => rfl
      | true => rw [hb] at hnot; simp at hnot
    have hmem := (list_contains_false_iff).mp hfalse
    have hc' : c = a ∨ c ∈ m.out p a := by
      rcases List.mem_cons.mp hc with h | h
      · exact Or.inl h
      · exact Or.inr h
    exact ⟨c, hc', hmem⟩
  · rintro ⟨hin, c, hc, hnotmem⟩
    refine ⟨hin, ?_⟩
    rw [List.any_eq_true]
    refine ⟨c, ?_, ?_⟩
    · apply List.mem_cons.mpr
      rcases hc with h | h
      · exact Or.inl h
      · exact Or.inr h
    · have hfalse : region.contains c = false := list_contains_false_iff.mpr hnotmem
      rw [hfalse]
      rfl

theorem eventAffectsRegion_false {m : MergedData} {p a : Nat} {region : List Nat} :
    eventAffectsRegion m p a region = false ↔
      a ∉ region ∧ ∀ c, c ∈ m.out p a → c ∉ region := by
  constructor
  · intro h
    constructor
    · intro ha
      have ht := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := region)).mpr (Or.inl ha)
      rw [h] at ht
      exact Bool.noConfusion ht
    · intro c hc hmem
      have ht := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := region)).mpr (Or.inr ⟨c, hc, hmem⟩)
      rw [h] at ht
      exact Bool.noConfusion ht
  · rintro ⟨ha, hout⟩
    unfold eventAffectsRegion
    rw [List.any_eq_false]
    intro c hc
    have hcf : region.contains c = false := by
      apply list_contains_false_iff.mpr
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ha
      · exact hout c hc'
    intro htrue
    rw [hcf] at htrue
    exact Bool.noConfusion htrue

theorem eventAffectsRegion_true_of_mem {m : MergedData} {p a c : Nat} {region : List Nat}
    (h : c = a ∨ c ∈ m.out p a) (hcmem : c ∈ region) :
    eventAffectsRegion m p a region = true := by
  apply (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := region)).mpr
  rcases h with rfl | hout
  · exact Or.inl hcmem
  · exact Or.inr ⟨c, hout, hcmem⟩

theorem eventVisible_true_of_affects {m : MergedData} {p a : Nat} {region : List Nat}
    (hin : eventAffectsRegion m p a region = true)
    (hout : ∃ c, (c = a ∨ c ∈ m.out p a) ∧ c ∉ region) :
    eventVisibleBool m p a region = true :=
  eventVisibleBool_true.mpr ⟨hin, hout⟩

theorem out_mem_bound {lv : LevelData} {m : MergedData} (hv : MergedValid lv m)
    {p a x : Nat} (hp : p = 0 ∨ p = 1) (ha : a < m.M) (hx : x ∈ m.out p a) :
    x < m.M := by
  have hEff := hv.effFacts p hp a ha
  dsimp only at hEff
  have hBound := hEff.2.2.2.1
  exact hBound x hx

theorem nodeVis_code_eq_bitSet {m : MergedData} {node : Node} {a p : Nat}
    (ha : a < m.M) (hp : p = 0 ∨ p = 1) :
    nodeVis m node (2 * a + p) = bitSet node.visMask (2 * a + p) := by
  unfold nodeVis
  have hlt : 2 * a + p < 2 * m.M := by
    rcases hp with rfl | rfl <;> omega
  simp [hlt]

theorem code_lt_HIDDEN {m : MergedData} (hsmall : 2 * m.M < HIDDEN)
    {a p : Nat} (ha : a < m.M) (hp : p = 0 ∨ p = 1) :
    2 * a + p < HIDDEN := by
  rcases hp with rfl | rfl <;> omega

theorem eventLabel_parity {m : MergedData} {node : Node} {a p : Nat}
    (hp : p = 0 ∨ p = 1) :
    eventLabel m node a p % 2 = p := by
  unfold eventLabel
  by_cases hv : nodeVis m node (2 * a + p) = true
  · rw [if_pos hv]
    rcases hp with rfl | rfl <;> simp
  · rw [if_neg hv]
    rcases hp with rfl | rfl <;> simp [HIDDEN]

theorem mergedSteps_cons_iff {lv : LevelData} {m : MergedData}
    {u u' : Nat → Nat} {p p' a : Nat} {as : List Nat} :
    MergedSteps lv m u p (a :: as) u' p' ↔
      u a ≠ 0 ∧ MergedSteps lv m (stepMerged lv m u p a) (p ^^^ 1) as u' p' := by
  change (MergedStep lv m u p a (stepMerged lv m u p a) ∧
      MergedSteps lv m (stepMerged lv m u p a) (p ^^^ 1) as u' p') ↔ _
  unfold MergedStep
  constructor
  · intro h
    rcases h with ⟨hstep, hrest⟩
    exact ⟨hstep.1, hrest⟩
  · rintro ⟨hne, hrest⟩
    exact ⟨⟨hne, rfl⟩, hrest⟩

theorem mergedSteps_nil_iff {lv : LevelData} {m : MergedData}
    {u u' : Nat → Nat} {p p' : Nat} :
    MergedSteps lv m u p [] u' p' ↔ u' = u ∧ p' = p := by
  rfl

theorem leaf_path_of_trace {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) {comp mask : Nat} {nfa : NFA}
    (hleaf : ValidNode lv m (.leaf comp mask nfa))
    {w : List Nat} {u u' : Nat → Nat} {p p' : Nat}
    (hsteps : MergedSteps lv m u p w u' p')
    (hp : p = 0 ∨ p = 1)
    (hw : ∀ a, a ∈ w → a < m.M)
    (hsmall : u comp ≤ 2) :
    Path nfa (u comp) (traceNode m (.leaf comp mask nfa) p w) (u' comp) := by
  induction w generalizing u p with
  | nil =>
      rw [mergedSteps_nil_iff] at hsteps
      rcases hsteps with ⟨hu', hp'⟩
      rw [hu']
      exact Path.nil (u comp)
  | cons a as ih =>
      rw [mergedSteps_cons_iff] at hsteps
      rcases hsteps with ⟨hneA, htail⟩
      have hcompM : comp < m.M := hleaf.1
      have hp1 : (p ^^^ 1) = 0 ∨ (p ^^^ 1) = 1 := by
        rcases hp with rfl | rfl <;> simp
      have hwTail : ∀ b, b ∈ as → b < m.M := by
        intro b hb; exact hw b (by simp [hb])
      let u1 := stepMerged lv m u p a
      have hsmall1 : u1 comp ≤ 2 := stepMerged_small hp hcompM hsmall
      have htailPath := ih htail hp1 hwTail hsmall1
      dsimp only [traceNode]
      by_cases hAff : eventAffectsRegion m p a (Node.leaf comp mask nfa).region = true
      · rw [if_pos hAff]
        have hAff' : a = comp ∨ comp ∈ m.out p a := by
          have h := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := [comp])).mp hAff
          rcases h with h | ⟨c, hc, hcmem⟩
          · exact Or.inl (by simpa using h)
          · have hcEq : c = comp := by simpa using hcmem
            exact Or.inr (hcEq ▸ hc)
        have hlabel : eventLabel m (.leaf comp mask nfa) a p = labelForMask m mask a p := rfl
        have hedge : nfa.edge (u comp) (eventLabel m (.leaf comp mask nfa) a p) (u1 comp) := by
          have hleafCond := hleaf.2.2.2.2.2.2.2 a (hw a (by simp)) p hp (u comp) (by omega)
          by_cases haeq : a = comp
          · subst a
            have hval : u1 comp = u comp - 1 := by
              dsimp only [u1]
              rw [stepMerged_value hcompM]
              have hnotSelf : comp ∉ m.out p comp := out_irrefl hv hp hcompM
              simp [hnotSelf]
            rw [hval]
            have hedgeL := hleafCond.1 rfl hneA
            simpa [hlabel] using hedgeL
          · have hout : comp ∈ m.out p a := by
              rcases hAff' with h | h
              · exact absurd h haeq
              · exact h
            have hval : u1 comp = min 2 (u comp + 1) := by
              dsimp only [u1]
              rw [stepMerged_value hcompM]
              have hne : ¬ comp = a := fun h => haeq h.symm
              simp [hout, hne]
            rw [hval]
            have hedgeL := hleafCond.2 haeq hout
            simpa [hlabel] using hedgeL
        exact Path.cons hedge htailPath
      · rw [if_neg hAff]
        have hfalseEq : eventAffectsRegion m p a (Node.leaf comp mask nfa).region = false := by
          cases hb : eventAffectsRegion m p a (Node.leaf comp mask nfa).region with
          | false => rfl
          | true => exact absurd hb hAff
        have hFalse := (eventAffectsRegion_false (m := m) (p := p) (a := a) (region := [comp])).mp hfalseEq
        have hneq : a ≠ comp := by
          intro heq
          apply hFalse.1
          simp [heq]
        have houtNot : comp ∉ m.out p a := by
          intro hm
          exact hFalse.2 comp hm (by simp)
        have hu1 : u1 comp = u comp := by
          dsimp only [u1]
          rw [stepMerged_value hcompM]
          have hne : ¬ comp = a := fun h => hneq h.symm
          simp [houtNot, hne]
        have hu1' : stepMerged lv m u p a comp = u comp := by simpa [u1] using hu1
        rw [hu1'] at htailPath
        exact htailPath

/-! ### Raw product edge membership helpers -/

theorem rawProdEdges_left_hidden {m : MergedData} {L R : Node} {qL qR l tL : Nat}
    (he : L.nfa.edge qL l tL) (hl : l ≥ HIDDEN) :
    (l, tL, qR) ∈ rawProdEdges m L R qL qR := by
  unfold rawProdEdges
  unfold NFA.edge at he
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨(l, tL), he, ?_⟩
  simp [hl]

theorem rawProdEdges_left_unshared {m : MergedData} {L R : Node} {qL qR l tL : Nat}
    (he : L.nfa.edge qL l tL) (hl : ¬ l ≥ HIDDEN)
    (hvis : nodeVis m R l = false) :
    (l, tL, qR) ∈ rawProdEdges m L R qL qR := by
  unfold rawProdEdges
  unfold NFA.edge at he
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨(l, tL), he, ?_⟩
  have hvis' : ¬ nodeVis m R l = true := by simp [hvis]
  simp [hl, hvis']

theorem rawProdEdges_left_shared {m : MergedData} {L R : Node} {qL qR l tL tR : Nat}
    (heL : L.nfa.edge qL l tL) (heR : R.nfa.edge qR l tR)
    (hl : ¬ l ≥ HIDDEN) (hvis : nodeVis m R l = true) :
    (l, tL, tR) ∈ rawProdEdges m L R qL qR := by
  unfold rawProdEdges
  unfold NFA.edge at heL heR
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨(l, tL), heL, ?_⟩
  simp only [hl, if_false, hvis, if_true]
  apply List.mem_filterMap.mpr
  refine ⟨(l, tR), heR, ?_⟩
  simp

theorem rawProdEdges_right_hidden {m : MergedData} {L R : Node} {qL qR l tR : Nat}
    (he : R.nfa.edge qR l tR) (hl : l ≥ HIDDEN) :
    (l, qL, tR) ∈ rawProdEdges m L R qL qR := by
  unfold rawProdEdges
  unfold NFA.edge at he
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(l, tR), he, ?_⟩
  simp [hl]

theorem rawProdEdges_right_unshared {m : MergedData} {L R : Node} {qL qR l tR : Nat}
    (he : R.nfa.edge qR l tR) (hl : ¬ l ≥ HIDDEN)
    (hvis : nodeVis m L l = false) :
    (l, qL, tR) ∈ rawProdEdges m L R qL qR := by
  unfold rawProdEdges
  unfold NFA.edge at he
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(l, tR), he, ?_⟩
  have hvis' : ¬ nodeVis m L l = true := by simp [hvis]
  simp [hl, hvis']

theorem rawProjEdges_mem {m : MergedData} {pMask : Nat} {L R : Node}
    {qL qR l tL tR : Nat}
    (h : (l, tL, tR) ∈ rawProdEdges m L R qL qR) :
    (projectLabelMask m pMask l, tL, tR) ∈ rawProjEdgesMask m pMask L R qL qR := by
  unfold rawProjEdgesMask
  exact List.mem_map.mpr ⟨(l, tL, tR), h, rfl⟩

/-! ### Path inversion and trace equations -/

theorem Path_nil_inv {a : NFA} {q s : Nat} (h : Path a q [] s) : q = s := by
  cases h with
  | nil => rfl

theorem Path_cons_inv {a : NFA} {q l s : Nat} {w : List Nat}
    (h : Path a q (l :: w) s) : ∃ r, a.edge q l r ∧ Path a r w s := by
  cases h with
  | cons he ht => exact ⟨_, he, ht⟩

theorem traceNode_nil (m : MergedData) (node : Node) (p : Nat) :
    traceNode m node p [] = [] := rfl

theorem traceNode_cons_pos {m : MergedData} {node : Node} {p a : Nat} {as : List Nat}
    (h : eventAffectsRegion m p a node.region = true) :
    traceNode m node p (a :: as) =
      eventLabel m node a p :: traceNode m node (p ^^^ 1) as := by
  dsimp only [traceNode]
  rw [if_pos h]

theorem traceNode_cons_neg {m : MergedData} {node : Node} {p a : Nat} {as : List Nat}
    (h : eventAffectsRegion m p a node.region = false) :
    traceNode m node p (a :: as) = traceNode m node (p ^^^ 1) as := by
  dsimp only [traceNode]
  have hnot : ¬ eventAffectsRegion m p a node.region = true := by
    rw [h]; simp
  rw [if_neg hnot]

theorem bool_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

theorem eventVisible_false_of_affects_false {m : MergedData} {p a : Nat} {region : List Nat}
    (h : eventAffectsRegion m p a region = false) :
    eventVisibleBool m p a region = false := by
  unfold eventAffectsRegion at h
  unfold eventVisibleBool
  rw [h]
  rfl

theorem eventVisible_false_all_in {m : MergedData} {p a : Nat} {region : List Nat}
    (hfalse : eventVisibleBool m p a region = false)
    (haff : eventAffectsRegion m p a region = true) :
    ∀ c, (c = a ∨ c ∈ m.out p a) → c ∈ region := by
  intro c hc
  by_cases hmem : c ∈ region
  · exact hmem
  · exfalso
    have htrue := eventVisibleBool_true.mpr ⟨haff, ⟨c, hc, hmem⟩⟩
    rw [hfalse] at htrue
    exact Bool.noConfusion htrue

theorem eventAffects_parent_of_child {m : MergedData} {p a : Nat}
    {parent left right : List Nat}
    (hpart : ∀ c, c ∈ parent ↔ c ∈ left ∨ c ∈ right)
    (h : eventAffectsRegion m p a left = true) :
    eventAffectsRegion m p a parent = true := by
  have h' := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := left)).mp h
  apply (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := parent)).mpr
  rcases h' with hmem | ⟨c, hc, hcm⟩
  · exact Or.inl ((hpart a).mpr (Or.inl hmem))
  · exact Or.inr ⟨c, hc, (hpart c).mpr (Or.inl hcm)⟩

theorem nodeVis_true_of_visible {m : MergedData} {node : Node} {p a : Nat}
    (hvis : VisMaskValid m node.region node.visMask)
    (ha : a < m.M) (hp : p = 0 ∨ p = 1)
    (hv : eventVisibleBool m p a node.region = true) :
    nodeVis m node (2 * a + p) = true := by
  rw [nodeVis_code_eq_bitSet ha hp]
  rw [hvis a ha p hp]
  exact hv

theorem nodeVis_false_of_affects_false {m : MergedData} {node : Node} {p a : Nat}
    (hvis : VisMaskValid m node.region node.visMask)
    (ha : a < m.M) (hp : p = 0 ∨ p = 1)
    (h : eventAffectsRegion m p a node.region = false) :
    nodeVis m node (2 * a + p) = false := by
  rw [nodeVis_code_eq_bitSet ha hp]
  rw [hvis a ha p hp]
  exact eventVisible_false_of_affects_false h

theorem eventLabel_of_vis_true {m : MergedData} {node : Node} {a p : Nat}
    (h : nodeVis m node (2 * a + p) = true) :
    eventLabel m node a p = 2 * a + p := by
  unfold eventLabel
  rw [if_pos h]

theorem eventLabel_of_vis_false {m : MergedData} {node : Node} {a p : Nat}
    (h : nodeVis m node (2 * a + p) = false) :
    eventLabel m node a p = HIDDEN + p := by
  unfold eventLabel
  have hnot : ¬ nodeVis m node (2 * a + p) = true := by rw [h]; simp
  rw [if_neg hnot]

theorem projectLabelMask_code {m : MergedData} {pMask a p : Nat}
    (hl : 2 * a + p < HIDDEN) (hp : p = 0 ∨ p = 1) :
    projectLabelMask m pMask (2 * a + p) = labelForMask m pMask a p := by
  unfold projectLabelMask labelForMask
  have hnot : ¬ 2 * a + p ≥ HIDDEN := by omega
  rw [if_neg hnot]
  rcases hp with rfl | rfl <;> simp

theorem projectLabelMask_hidden {m : MergedData} {pMask p : Nat} (hp : p < 2) :
    projectLabelMask m pMask (HIDDEN + p) = HIDDEN + p := by
  unfold projectLabelMask
  have hge : HIDDEN + p ≥ HIDDEN := by omega
  rw [if_pos hge]

theorem exists_affected_in_of_affects_true {m : MergedData} {p a : Nat} {region : List Nat}
    (h : eventAffectsRegion m p a region = true) :
    ∃ c, (c = a ∨ c ∈ m.out p a) ∧ c ∈ region := by
  have h' := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := region)).mp h
  rcases h' with hmem | ⟨c, hc, hcm⟩
  · exact ⟨a, Or.inl rfl, hmem⟩
  · exact ⟨c, Or.inr hc, hcm⟩

theorem nodeVis_false_of_all_in {m : MergedData} {node : Node} {p a : Nat}
    (hvis : VisMaskValid m node.region node.visMask)
    (ha : a < m.M) (hp : p = 0 ∨ p = 1)
    (hAll : ∀ c, (c = a ∨ c ∈ m.out p a) → c ∈ node.region) :
    nodeVis m node (2 * a + p) = false := by
  apply bool_false_of_not_true
  intro hTrue
  have hbit : bitSet node.visMask (2 * a + p) = true := by
    rw [← nodeVis_code_eq_bitSet (m := m) (node := node) ha hp]
    exact hTrue
  have hvb : eventVisibleBool m p a node.region = true := by
    have hv := hvis a ha p hp
    rw [hbit] at hv
    exact hv.symm
  rcases (eventVisibleBool_true (m := m) (p := p) (a := a) (region := node.region)).mp hvb with
    ⟨_, c, hcAff, hcNot⟩
  exact hcNot (hAll c hcAff)

theorem rawPath_of_trace_paths {lv : LevelData} {m : MergedData}
    {parent left right : Node}
    (hv : MergedValid lv m) (hsmall : 2 * m.M < HIDDEN)
    (hpart : ∀ c, c ∈ parent.region ↔ c ∈ left.region ∨ c ∈ right.region)
    (hdisj : ∀ c, c ∈ left.region → c ∉ right.region)
    (hvisL : VisMaskValid m left.region left.visMask)
    (hvisR : VisMaskValid m right.region right.visMask)
    (hvisP : VisMaskValid m parent.region parent.visMask)
    (w : List Nat) :
    ∀ (p : Nat), (p = 0 ∨ p = 1) →
    ∀ (qL qR sL sR : Nat),
      (∀ a, a ∈ w → a < m.M) →
      Path left.nfa qL (traceNode m left p w) sL →
      Path right.nfa qR (traceNode m right p w) sR →
      RawPath m parent.visMask left right qL qR
        (traceNode m parent p w) sL sR := by
  induction w with
  | nil =>
      intro p hp qL qR sL sR hw hL hR
      have hqL := Path_nil_inv hL
      have hqR := Path_nil_inv hR
      subst sL
      subst sR
      exact RawPath.nil qL qR
  | cons a as ih =>
      intro p hp qL qR sL sR hw hL hR
      have haM : a < m.M := hw a (by simp)
      have hp1 : (p ^^^ 1) = 0 ∨ (p ^^^ 1) = 1 := by
        rcases hp with rfl | rfl <;> simp
      have hwTail : ∀ b, b ∈ as → b < m.M := fun b hb => hw b (by simp [hb])
      by_cases hAL : eventAffectsRegion m p a left.region = true
      · by_cases hAR : eventAffectsRegion m p a right.region = true
        · -- both children affected
          have hParentAff : eventAffectsRegion m p a parent.region = true :=
            eventAffects_parent_of_child hpart hAL
          have hLd := hL
          rw [traceNode_cons_pos hAL] at hLd
          rcases Path_cons_inv hLd with ⟨tL, hedgeL, htailL⟩
          have hRd := hR
          rw [traceNode_cons_pos hAR] at hRd
          rcases Path_cons_inv hRd with ⟨tR, hedgeR, htailR⟩
          have hCL : ∃ c, (c = a ∨ c ∈ m.out p a) ∧ c ∈ left.region :=
            exists_affected_in_of_affects_true hAL
          have hCR : ∃ c, (c = a ∨ c ∈ m.out p a) ∧ c ∈ right.region :=
            exists_affected_in_of_affects_true hAR
          have hOutL : ∃ c, (c = a ∨ c ∈ m.out p a) ∧ c ∉ left.region := by
            rcases hCR with ⟨c, hc, hcr⟩
            refine ⟨c, hc, ?_⟩
            intro hcl
            exact hdisj c hcl hcr
          have hOutR : ∃ c, (c = a ∨ c ∈ m.out p a) ∧ c ∉ right.region := by
            rcases hCL with ⟨c, hc, hcl⟩
            refine ⟨c, hc, ?_⟩
            intro hcr
            exact hdisj c hcl hcr
          have hVisBL : eventVisibleBool m p a left.region = true :=
            eventVisibleBool_true.mpr ⟨hAL, hOutL⟩
          have hVisBR : eventVisibleBool m p a right.region = true :=
            eventVisibleBool_true.mpr ⟨hAR, hOutR⟩
          have hNodeVisL : nodeVis m left (2 * a + p) = true :=
            nodeVis_true_of_visible hvisL haM hp hVisBL
          have hNodeVisR : nodeVis m right (2 * a + p) = true :=
            nodeVis_true_of_visible hvisR haM hp hVisBR
          have hLabelL : eventLabel m left a p = 2 * a + p :=
            eventLabel_of_vis_true hNodeVisL
          have hLabelR : eventLabel m right a p = 2 * a + p :=
            eventLabel_of_vis_true hNodeVisR
          have hCodeHid : 2 * a + p < HIDDEN := code_lt_HIDDEN hsmall haM hp
          have hLabelL' : left.nfa.edge qL (2 * a + p) tL := by
            rw [hLabelL] at hedgeL; exact hedgeL
          have hLabelR' : right.nfa.edge qR (2 * a + p) tR := by
            rw [hLabelR] at hedgeR; exact hedgeR
          have hraw : (2 * a + p, tL, tR) ∈ rawProdEdges m left right qL qR :=
            rawProdEdges_left_shared hLabelL' hLabelR' (by omega) hNodeVisR
          have hproj : projectLabelMask m parent.visMask (2 * a + p) =
              eventLabel m parent a p := by
            change projectLabelMask m parent.visMask (2 * a + p) =
              labelForMask m parent.visMask a p
            exact projectLabelMask_code hCodeHid hp
          have hrawP : (projectLabelMask m parent.visMask (2 * a + p), tL, tR) ∈
              rawProjEdgesMask m parent.visMask left right qL qR :=
            rawProjEdges_mem hraw
          rw [hproj] at hrawP
          rw [traceNode_cons_pos hParentAff]
          apply RawPath.cons hrawP
          exact ih (p ^^^ 1) hp1 tL tR sL sR hwTail htailL htailR
        · -- left only
          have hARf : eventAffectsRegion m p a right.region = false :=
            bool_false_of_not_true hAR
          have hParentAff : eventAffectsRegion m p a parent.region = true :=
            eventAffects_parent_of_child hpart hAL
          have hLd := hL
          rw [traceNode_cons_pos hAL] at hLd
          rcases Path_cons_inv hLd with ⟨tL, hedgeL, htailL⟩
          have hR' := hR
          rw [traceNode_cons_neg hARf] at hR'
          have hvisRfalse : nodeVis m right (2 * a + p) = false :=
            nodeVis_false_of_affects_false hvisR haM hp hARf
          by_cases hvL : nodeVis m left (2 * a + p) = true
          · have hLabelL : eventLabel m left a p = 2 * a + p :=
              eventLabel_of_vis_true hvL
            have hCodeHid : 2 * a + p < HIDDEN := code_lt_HIDDEN hsmall haM hp
            have hLedge : left.nfa.edge qL (2 * a + p) tL := by
              rw [hLabelL] at hedgeL; exact hedgeL
            have hraw := rawProdEdges_left_unshared (qR := qR) hLedge (by omega) hvisRfalse
            have hproj : projectLabelMask m parent.visMask (2 * a + p) =
                eventLabel m parent a p := by
              change projectLabelMask m parent.visMask (2 * a + p) =
                labelForMask m parent.visMask a p
              exact projectLabelMask_code hCodeHid hp
            have hrawP : (projectLabelMask m parent.visMask (2 * a + p), tL, qR) ∈
                rawProjEdgesMask m parent.visMask left right qL qR :=
              rawProjEdges_mem hraw
            rw [hproj] at hrawP
            rw [traceNode_cons_pos hParentAff]
            apply RawPath.cons hrawP
            exact ih (p ^^^ 1) hp1 tL qR sL sR hwTail htailL hR'
          · have hvLf : nodeVis m left (2 * a + p) = false :=
              bool_false_of_not_true hvL
            have hLabelL : eventLabel m left a p = HIDDEN + p :=
              eventLabel_of_vis_false hvLf
            have hLedge : left.nfa.edge qL (HIDDEN + p) tL := by
              rw [hLabelL] at hedgeL; exact hedgeL
            have hraw := rawProdEdges_left_hidden (m:=m) (L:=left) (R:=right) (qL:=qL) (qR:=qR) (l:=HIDDEN+p) (tL:=tL) hLedge (by omega)
            -- left unable to see the event means all effects lie inside left
            have hbitsFalse : bitSet left.visMask (2 * a + p) = false := by
              have h := nodeVis_code_eq_bitSet (m := m) (node := left) haM hp
              rw [hvLf] at h
              exact h.symm
            have hEBL : eventVisibleBool m p a left.region = false := by
              have h := hvisL a haM p hp
              rw [hbitsFalse] at h
              exact h.symm
            have hAllLeft : ∀ c, (c = a ∨ c ∈ m.out p a) → c ∈ left.region :=
              eventVisible_false_all_in hEBL hAL
            have hAllParent : ∀ c, (c = a ∨ c ∈ m.out p a) → c ∈ parent.region := by
              intro c hc
              exact (hpart c).mpr (Or.inl (hAllLeft c hc))
            have hParentFalse : nodeVis m parent (2 * a + p) = false :=
              nodeVis_false_of_all_in hvisP haM hp hAllParent
            have hproj : projectLabelMask m parent.visMask (HIDDEN + p) =
                eventLabel m parent a p := by
              rw [projectLabelMask_hidden (by omega),
                eventLabel_of_vis_false hParentFalse]
            have hrawP : (projectLabelMask m parent.visMask (HIDDEN + p), tL, qR) ∈
                rawProjEdgesMask m parent.visMask left right qL qR :=
              rawProjEdges_mem hraw
            rw [hproj] at hrawP
            rw [traceNode_cons_pos hParentAff]
            apply RawPath.cons hrawP
            exact ih (p ^^^ 1) hp1 tL qR sL sR hwTail htailL hR'
      · -- left not affected
        have hALf : eventAffectsRegion m p a left.region = false :=
          bool_false_of_not_true hAL
        have hL' := hL
        rw [traceNode_cons_neg hALf] at hL'
        by_cases hAR : eventAffectsRegion m p a right.region = true
        · -- right only
          have hParentAff : eventAffectsRegion m p a parent.region = true := by
            -- parent affects via right
            have h := exists_affected_in_of_affects_true hAR
            rcases h with ⟨c, hc, hcr⟩
            apply (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := parent.region)).mpr
            have hcp : c ∈ parent.region := (hpart c).mpr (Or.inr hcr)
            rcases hc with rfl | hout
            · exact Or.inl hcp
            · exact Or.inr ⟨c, hout, hcp⟩
          have hRd := hR
          rw [traceNode_cons_pos hAR] at hRd
          rcases Path_cons_inv hRd with ⟨tR, hedgeR, htailR⟩
          have hvisLfalse : nodeVis m left (2 * a + p) = false :=
            nodeVis_false_of_affects_false hvisL haM hp hALf
          by_cases hvR : nodeVis m right (2 * a + p) = true
          · have hLabelR : eventLabel m right a p = 2 * a + p :=
              eventLabel_of_vis_true hvR
            have hCodeHid : 2 * a + p < HIDDEN := code_lt_HIDDEN hsmall haM hp
            have hRedge : right.nfa.edge qR (2 * a + p) tR := by
              rw [hLabelR] at hedgeR; exact hedgeR
            have hraw := rawProdEdges_right_unshared (qL := qL) hRedge (by omega) hvisLfalse
            have hproj : projectLabelMask m parent.visMask (2 * a + p) =
                eventLabel m parent a p := by
              change projectLabelMask m parent.visMask (2 * a + p) =
                labelForMask m parent.visMask a p
              exact projectLabelMask_code hCodeHid hp
            have hrawP : (projectLabelMask m parent.visMask (2 * a + p), qL, tR) ∈
                rawProjEdgesMask m parent.visMask left right qL qR :=
              rawProjEdges_mem hraw
            rw [hproj] at hrawP
            rw [traceNode_cons_pos hParentAff]
            apply RawPath.cons hrawP
            exact ih (p ^^^ 1) hp1 qL tR sL sR hwTail hL' htailR
          · have hvRf : nodeVis m right (2 * a + p) = false :=
              bool_false_of_not_true hvR
            have hLabelR : eventLabel m right a p = HIDDEN + p :=
              eventLabel_of_vis_false hvRf
            have hRedge : right.nfa.edge qR (HIDDEN + p) tR := by
              rw [hLabelR] at hedgeR; exact hedgeR
            have hraw := rawProdEdges_right_hidden (m:=m) (L:=left) (R:=right) (qL:=qL) (qR:=qR) (l:=HIDDEN+p) (tR:=tR) hRedge (by omega)
            have hbitsFalse : bitSet right.visMask (2 * a + p) = false := by
              have h := nodeVis_code_eq_bitSet (m := m) (node := right) haM hp
              rw [hvRf] at h
              exact h.symm
            have hEBR : eventVisibleBool m p a right.region = false := by
              have h := hvisR a haM p hp
              rw [hbitsFalse] at h
              exact h.symm
            have hAllRight : ∀ c, (c = a ∨ c ∈ m.out p a) → c ∈ right.region :=
              eventVisible_false_all_in hEBR hAR
            have hAllParent : ∀ c, (c = a ∨ c ∈ m.out p a) → c ∈ parent.region := by
              intro c hc
              exact (hpart c).mpr (Or.inr (hAllRight c hc))
            have hParentFalse : nodeVis m parent (2 * a + p) = false :=
              nodeVis_false_of_all_in hvisP haM hp hAllParent
            have hproj : projectLabelMask m parent.visMask (HIDDEN + p) =
                eventLabel m parent a p := by
              rw [projectLabelMask_hidden (by omega),
                eventLabel_of_vis_false hParentFalse]
            have hrawP : (projectLabelMask m parent.visMask (HIDDEN + p), qL, tR) ∈
                rawProjEdgesMask m parent.visMask left right qL qR :=
              rawProjEdges_mem hraw
            rw [hproj] at hrawP
            rw [traceNode_cons_pos hParentAff]
            apply RawPath.cons hrawP
            exact ih (p ^^^ 1) hp1 qL tR sL sR hwTail hL' htailR
        · -- neither affected
          have hARf : eventAffectsRegion m p a right.region = false :=
            bool_false_of_not_true hAR
          have hR' := hR
          rw [traceNode_cons_neg hARf] at hR'
          have hParentFalse : eventAffectsRegion m p a parent.region = false := by
            apply bool_false_of_not_true
            intro hPT
            have h := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := parent.region)).mp hPT
            rcases h with hmem | ⟨c, hc, hcm⟩
            · have hp' := (hpart a).mp hmem
              rcases hp' with hLmem | hRmem
              · have ht := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := left.region)).mpr (Or.inl hLmem)
                rw [hALf] at ht; exact Bool.noConfusion ht
              · have ht := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := right.region)).mpr (Or.inl hRmem)
                rw [hARf] at ht; exact Bool.noConfusion ht
            · have hcp := (hpart c).mp hcm
              rcases hcp with hLmem | hRmem
              · have ht := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := left.region)).mpr (Or.inr ⟨c, hc, hLmem⟩)
                rw [hALf] at ht; exact Bool.noConfusion ht
              · have ht := (eventAffectsRegion_true (m := m) (p := p) (a := a) (region := right.region)).mpr (Or.inr ⟨c, hc, hRmem⟩)
                rw [hARf] at ht; exact Bool.noConfusion ht
          rw [traceNode_cons_neg hParentFalse]
          exact ih (p ^^^ 1) hp1 qL qR sL sR hwTail hL' hR'

/-! ### Node language inclusion -/

theorem ValidNode.visMaskValid {lv : LevelData} {m : MergedData} {node : Node}
    (h : ValidNode lv m node) : VisMaskValid m node.region node.visMask := by
  cases node with
  | leaf comp mask nfa =>
      unfold ValidNode at h
      exact h.2.1
  | node region mask left right nfa pairs dense rel =>
      unfold ValidNode at h
      exact h.2.2.1

theorem ValidNode.wellFormed {lv : LevelData} {m : MergedData} {node : Node}
    (h : ValidNode lv m node) : node.nfa.WellFormed := by
  cases node with
  | leaf comp mask nfa =>
      unfold ValidNode at h
      exact h.2.2.1
  | node region mask left right nfa pairs dense rel =>
      unfold ValidNode at h
      exact h.2.2.2.2.2.2.2.1

theorem validNode_accepts_run {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) (hsmall : 2 * m.M < HIDDEN) :
    ∀ (node : Node), ValidNode lv m node →
      ∀ (w : List Nat) (u' : Nat → Nat) (p' : Nat),
        (∀ a, a ∈ w → a < m.M) →
        MergedSteps lv m (MergedInit lv m) 0 w u' p' →
        (∀ c, c ∈ node.region → u' c = lv.target 0 (m.canonAt c)) →
        ∃ q, Path node.nfa node.nfa.start (traceNode m node 0 w) q ∧
          node.nfa.acceptAt q = true := by
  intro node
  induction node with
  | leaf comp mask nfa =>
      intro hvalid w u' p' hw hrun hgoal
      unfold ValidNode at hvalid
      rcases hvalid with ⟨hcompM, hvis, hwf, hstartEq, hstartLe, hacc, htgtLe, hleafCond⟩
      have hmemComp : comp ∈ (Node.leaf comp mask nfa).region := by
        change comp ∈ [comp]
        simp
      have hgoalC : u' comp = lv.target 0 (m.canonAt comp) := hgoal comp hmemComp
      have hsmallStart : MergedInit lv m comp ≤ 2 := by
        unfold MergedInit
        rw [← hstartEq]
        exact hstartLe
      have hpath := leaf_path_of_trace hv
        (comp := comp) (mask := mask) (nfa := nfa)
        (by
          unfold ValidNode
          exact ⟨hcompM, hvis, hwf, hstartEq, hstartLe, hacc, htgtLe, hleafCond⟩)
        (w := w) (u := MergedInit lv m) (u' := u') (p := 0) (p' := p')
        hrun (Or.inl rfl) hw hsmallStart
      refine ⟨u' comp, ?_, ?_⟩
      · have hstartNode : MergedInit lv m comp = nfa.start := by
          unfold MergedInit
          rw [hstartEq]
        have hpath' : Path nfa nfa.start (traceNode m (.leaf comp mask nfa) 0 w) (u' comp) := by
          rw [← hstartNode]
          exact hpath
        exact hpath'
      · rw [hgoalC]
        exact hacc
  | node region mask left right nfa pairs dense rel ihL ihR =>
      intro hvalid w u' p' hw hrun hgoal
      unfold ValidNode at hvalid
      rcases hvalid with
        ⟨hregionNodup, hregionBound, hvisP, hvalidL, hvalidR,
          hpart, hdisj, hwfP, hrel⟩
      have hregionL : ∀ c, c ∈ left.region → c ∈ region := by
        intro c hc
        exact (hpart c).mpr (Or.inl hc)
      have hregionR : ∀ c, c ∈ right.region → c ∈ region := by
        intro c hc
        exact (hpart c).mpr (Or.inr hc)
      have hgoalL : ∀ c, c ∈ left.region → u' c = lv.target 0 (m.canonAt c) :=
        fun c hc => hgoal c (hregionL c hc)
      have hgoalR : ∀ c, c ∈ right.region → u' c = lv.target 0 (m.canonAt c) :=
        fun c hc => hgoal c (hregionR c hc)
      rcases ihL hvalidL w u' p' hw hrun hgoalL with ⟨qL, hpathL, haccL⟩
      rcases ihR hvalidR w u' p' hw hrun hgoalR with ⟨qR, hpathR, haccR⟩
      have hvisL : VisMaskValid m left.region left.visMask :=
        ValidNode.visMaskValid hvalidL
      have hvisR : VisMaskValid m right.region right.visMask :=
        ValidNode.visMaskValid hvalidR
      have hrawPath := rawPath_of_trace_paths (lv := lv) (m := m)
        (parent := Node.node region mask left right nfa pairs dense rel)
        (left := left) (right := right)
        hv hsmall hpart hdisj hvisL hvisR hvisP w 0 (Or.inl rfl)
        left.nfa.start right.nfa.start qL qR hw hpathL hpathR
      have hwfL := ValidNode.wellFormed hvalidL
      have hwfR := ValidNode.wellFormed hvalidR
      have hrel' := hrel
      unfold RelTableValid at hrel'
      dsimp only at hrel'
      rcases hrel' with ⟨hrelSize, hpairValid, hstartInfo, hperAll⟩
      let v0 := dense.getD (left.nfa.start * right.nfa.n + right.nfa.start) 0
      let j0 := v0 - 1
      rcases hstartInfo with ⟨hv0ne, hj0, hpairsj0, hstartRel⟩
      have haccBoth : (left.nfa.acceptAt qL && right.nfa.acceptAt qR) = true := by
        simp [haccL, haccR]
      have hlift := rawPath_lift hrel hwfL hwfR hrawPath
        hwfL.1 hwfR.1 j0 hj0 hpairsj0 haccBoth
      rcases hlift with ⟨_, hforall⟩
      rcases hforall nfa.start hstartRel with ⟨qf, hqacc, hpathQ⟩
      exact ⟨qf, hpathQ, hqacc⟩

theorem projectLabelMask_parity (m : MergedData) (mask l : Nat) :
    projectLabelMask m mask l % 2 = l % 2 := by
  unfold projectLabelMask
  by_cases hge : l ≥ HIDDEN
  · rw [if_pos hge]
  · rw [if_neg hge]
    by_cases hvis : (l < 2 * m.M && bitSet mask l) = true
    · rw [if_pos hvis]
    · rw [if_neg hvis]
      simp [HIDDEN, Nat.add_mod]

theorem ValidNode.regionBound {lv : LevelData} {m : MergedData} {node : Node}
    (h : ValidNode lv m node) : ∀ c, c ∈ node.region → c < m.M := by
  cases node with
  | leaf comp mask nfa =>
      unfold ValidNode at h
      intro c hc
      change c ∈ [comp] at hc
      simp at hc
      rw [hc]
      exact h.1
  | node region mask left right nfa pairs dense rel =>
      unfold ValidNode at h
      exact h.2.1

def AlternatingWord : Nat → List Nat → Prop
  | _, [] => True
  | p, l :: ls => l % 2 = p ∧ AlternatingWord (p ^^^ 1) ls

def RootInvariant (m : MergedData) (left right : Node) (words : Array Nat) : Prop :=
  words.size = rootRequiredWords left.nfa.n right.nfa.n ∧
  getBit words (rootStateId right.nfa.n left.nfa.start right.nfa.start 0) = true ∧
  ∀ qL, qL < left.nfa.n → ∀ qR, qR < right.nfa.n →
    ∀ pe, (pe = 0 ∨ pe = 1) →
      getBit words (rootStateId right.nfa.n qL qR pe) = true →
        (left.nfa.acceptAt qL && right.nfa.acceptAt qR) = false ∧
        ∀ e, e ∈ rawProdEdges m left right qL qR →
          e.1 % 2 = pe →
            getBit words (rootStateId right.nfa.n e.2.1 e.2.2 (pe ^^^ 1)) = true

theorem rootInvariant_no_accept_path {m : MergedData} {left right : Node}
    {words : Array Nat}
    (hinv : RootInvariant m left right words)
    (hwfL : left.nfa.WellFormed) (hwfR : right.nfa.WellFormed) :
    ∀ (qL qR sL sR : Nat) (w : List Nat),
      RawPath m 0 left right qL qR w sL sR →
      qL < left.nfa.n → qR < right.nfa.n →
      (∀ p, (p = 0 ∨ p = 1) → AlternatingWord p w →
        getBit words (rootStateId right.nfa.n qL qR p) = true →
        (left.nfa.acceptAt sL && right.nfa.acceptAt sR) = true → False) := by
  intro qL qR sL sR w hpath
  let motive : (qL qR : Nat) → (w : List Nat) → (sL sR : Nat) →
      RawPath m 0 left right qL qR w sL sR → Prop :=
    fun qL qR w sL sR _ =>
      qL < left.nfa.n → qR < right.nfa.n →
      (∀ p, (p = 0 ∨ p = 1) → AlternatingWord p w →
        getBit words (rootStateId right.nfa.n qL qR p) = true →
        (left.nfa.acceptAt sL && right.nfa.acceptAt sR) = true → False)
  change motive qL qR w sL sR hpath
  refine @RawPath.rec m 0 left right motive ?nil ?cons qL qR w sL sR hpath
  · intro qL qR hqL hqR p hp halt hbit hacc
    have hnoAcc := (hinv.2.2 qL hqL qR hqR p hp hbit).1
    rw [hacc] at hnoAcc
    exact Bool.noConfusion hnoAcc
  · intro qL qR tL tR lab sL sR wTail hedge htail ih hqL hqR p hp halt hbit hacc
    rcases halt with ⟨hparLab, haltTail⟩
    have hp1 : (p ^^^ 1) = 0 ∨ (p ^^^ 1) = 1 := by
      rcases hp with rfl | rfl <;> simp
    rcases List.mem_map.mp hedge with ⟨e, hraw, heq⟩
    rcases e with ⟨l, t1, t2⟩
    have ht1 : t1 = tL := by
      have := congrArg (fun x : Nat × Nat × Nat => x.2.1) heq
      simpa using this
    have ht2 : t2 = tR := by
      have := congrArg (fun x : Nat × Nat × Nat => x.2.2) heq
      simpa using this
    have hlab : lab = projectLabelMask m 0 l := by
      have := congrArg (fun x : Nat × Nat × Nat => x.1) heq
      simpa using this.symm
    have hraw' : (l, tL, tR) ∈ rawProdEdges m left right qL qR := by
      rw [← ht1, ← ht2]
      exact hraw
    have hpar : l % 2 = p := by
      rw [← projectLabelMask_parity m 0 l, ← hlab]
      exact hparLab
    have hnext := (hinv.2.2 qL hqL qR hqR p hp hbit).2 (l, tL, tR) hraw' hpar
    have hbounds := rawProjEdges_targets_bounds hwfL hwfR hqL hqR hedge
    exact ih hbounds.1 hbounds.2 (p ^^^ 1) hp1 haltTail hnext hacc


def dummyNFA : NFA := ⟨0, 0, #[], #[]⟩

theorem visMaskValid_root_zero {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) :
    VisMaskValid m (List.range m.M) 0 := by
  intro a haM p hp
  have hbit : bitSet 0 (2 * a + p) = false := by
    unfold bitSet
    simp
  rw [hbit]
  have hEb : eventVisibleBool m p a (List.range m.M) = false := by
    apply bool_false_of_not_true
    intro htrue
    rcases (eventVisibleBool_true (m := m) (p := p) (a := a) (region := List.range m.M)).mp htrue with
      ⟨_, c, hcAff, hcNot⟩
    have hcM : c < m.M := by
      rcases hcAff with rfl | hout
      · exact haM
      · exact out_mem_bound hv hp haM hout
    have hcRange : c ∈ List.range m.M := List.mem_range.mpr hcM
    exact hcNot hcRange
  exact hEb.symm

theorem alternating_trace_root {m : MergedData} {left right : Node}
    (w : List Nat) :
    ∀ (p : Nat), (p = 0 ∨ p = 1) → (∀ a, a ∈ w → a < m.M) →
      AlternatingWord p
        (traceNode m (Node.node (List.range m.M) 0 left right dummyNFA #[] #[] #[]) p w) := by
  induction w with
  | nil =>
      intro p hp hw
      trivial
  | cons a as ih =>
      intro p hp hw
      have haM : a < m.M := hw a (by simp)
      have hp1 : (p ^^^ 1) = 0 ∨ (p ^^^ 1) = 1 := by
        rcases hp with rfl | rfl <;> simp
      have hwTail : ∀ b, b ∈ as → b < m.M := fun b hb => hw b (by simp [hb])
      have hAff : eventAffectsRegion m p a
          (Node.node (List.range m.M) 0 left right dummyNFA #[] #[] #[]).region = true := by
        apply (eventAffectsRegion_true (m := m) (p := p) (a := a)
          (region := List.range m.M)).mpr
        exact Or.inl (List.mem_range.mpr haM)
      rw [traceNode_cons_pos hAff]
      have hvisFalse : nodeVis m
          (Node.node (List.range m.M) 0 left right dummyNFA #[] #[] #[]) (2 * a + p) = false := by
        unfold nodeVis
        change (2 * a + p < 2 * m.M && bitSet 0 (2 * a + p)) = false
        have hb : bitSet 0 (2 * a + p) = false := by
          unfold bitSet
          simp
        rw [hb]
        simp
      have hLabel : eventLabel m
          (Node.node (List.range m.M) 0 left right dummyNFA #[] #[] #[]) a p = HIDDEN + p :=
        eventLabel_of_vis_false hvisFalse
      rw [hLabel]
      have hpar : (HIDDEN + p) % 2 = p := by
        rcases hp with rfl | rfl <;> simp [HIDDEN]
      exact ⟨hpar, ih (p ^^^ 1) hp1 hwTail⟩

theorem validTop_blocks_run {lv : LevelData} {m : MergedData}
    {left right : Node} {words : Array Nat}
    (hv : MergedValid lv m) (hsmall : 2 * m.M < HIDDEN)
    (htop : ValidTop lv m left right)
    (hinv : RootInvariant m left right words) :
    ∀ (w : List Nat) (u' : Nat → Nat) (p' : Nat),
      (∀ a, a ∈ w → a < m.M) →
      MergedSteps lv m (MergedInit lv m) 0 w u' p' →
      (∀ c, c < m.M → u' c = lv.target 0 (m.canonAt c)) → False := by
  intro w u' p' hw hrun hgoal
  rcases htop with ⟨hvalidL, hvalidR, hcover, hdisj⟩
  have hbL := ValidNode.regionBound hvalidL
  have hbR := ValidNode.regionBound hvalidR
  have hgoalL : ∀ c, c ∈ left.region → u' c = lv.target 0 (m.canonAt c) :=
    fun c hc => hgoal c (hbL c hc)
  have hgoalR : ∀ c, c ∈ right.region → u' c = lv.target 0 (m.canonAt c) :=
    fun c hc => hgoal c (hbR c hc)
  rcases validNode_accepts_run hv hsmall left hvalidL w u' p' hw hrun hgoalL with
    ⟨qL, hpathL, haccL⟩
  rcases validNode_accepts_run hv hsmall right hvalidR w u' p' hw hrun hgoalR with
    ⟨qR, hpathR, haccR⟩
  have hvisL : VisMaskValid m left.region left.visMask := ValidNode.visMaskValid hvalidL
  have hvisR : VisMaskValid m right.region right.visMask := ValidNode.visMaskValid hvalidR
  have hvisRoot : VisMaskValid m (List.range m.M) 0 := visMaskValid_root_zero hv
  have hpartRoot : ∀ c, c ∈
      (Node.node (List.range m.M) 0 left right dummyNFA #[] #[] #[]).region ↔
        c ∈ left.region ∨ c ∈ right.region := by
    intro c
    change c ∈ List.range m.M ↔ c ∈ left.region ∨ c ∈ right.region
    constructor
    · intro hc
      exact (hcover c).mp (List.mem_range.mp hc)
    · intro hc
      exact List.mem_range.mpr ((hcover c).mpr hc)
  have hrawPath := rawPath_of_trace_paths (lv := lv) (m := m)
    (parent := Node.node (List.range m.M) 0 left right dummyNFA #[] #[] #[])
    (left := left) (right := right)
    hv hsmall hpartRoot hdisj hvisL hvisR hvisRoot w 0 (Or.inl rfl)
    left.nfa.start right.nfa.start qL qR hw hpathL hpathR
  have haccBoth : (left.nfa.acceptAt qL && right.nfa.acceptAt qR) = true := by
    simp [haccL, haccR]
  have halt := alternating_trace_root (m := m) (left := left) (right := right) w 0 (Or.inl rfl) hw
  have hwfL : left.nfa.WellFormed := ValidNode.wellFormed hvalidL
  have hwfR : right.nfa.WellFormed := ValidNode.wellFormed hvalidR
  have hno := rootInvariant_no_accept_path hinv hwfL hwfR
    left.nfa.start right.nfa.start qL qR
    (traceNode m (Node.node (List.range m.M) 0 left right dummyNFA #[] #[] #[]) 0 w)
    hrawPath hwfL.1 hwfR.1 0 (Or.inl rfl) halt hinv.2.1 haccBoth
  exact hno
