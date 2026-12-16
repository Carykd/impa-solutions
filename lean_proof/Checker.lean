import Automata

set_option autoImplicit false
set_option linter.deprecated false

/-! ## Executable boolean checkers and their soundness -/

theorem bool_and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  simp [Bool.and_eq_true]

def NFA.edgeB (a : NFA) (q l t : Nat) : Bool :=
  (a.trans.getD q []).contains (l, t)

theorem NFA.edgeB_iff {a : NFA} {q l t : Nat} :
    a.edgeB q l t = true ↔ a.edge q l t := by
  unfold edgeB edge
  exact List.contains_iff_mem

def checkNFAWF (a : NFA) : Bool :=
  (a.start < a.n) &&
  (a.accept.size == a.n) &&
  (a.trans.size == a.n) &&
  allRange a.n (fun q => (a.trans.getD q []).all (fun e => e.2 < a.n))

theorem checkNFAWF_sound {a : NFA} (h : checkNFAWF a = true) : a.WellFormed := by
  unfold checkNFAWF at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hstart, hacc, htrans, hrows⟩
  refine ⟨of_decide_eq_true hstart, beq_iff_eq.mp hacc, beq_iff_eq.mp htrans, ?_⟩
  intro q hq e he
  have hrow := allRange_sound hrows q hq
  have hb := List.all_eq_true.mp hrow e he
  exact of_decide_eq_true hb

def checkVisMask (m : MergedData) (region : List Nat) (mask : Nat) : Bool :=
  allRange m.M (fun a => allRange 2 (fun p =>
    bitSet mask (2 * a + p) == eventVisibleBool m p a region))

theorem checkVisMask_sound {m : MergedData} {region : List Nat} {mask : Nat}
    (h : checkVisMask m region mask = true) : VisMaskValid m region mask := by
  intro a ha p hp
  have ha' := allRange_sound h a ha
  have hp2 : p < 2 := by rcases hp with rfl | rfl <;> omega
  have hb := allRange_sound ha' p hp2
  exact beq_iff_eq.mp hb

def checkRegion (m : MergedData) (region : List Nat) : Bool :=
  decide region.Nodup && region.all (fun c => c < m.M)

theorem checkRegion_sound {m : MergedData} {region : List Nat}
    (h : checkRegion m region = true) :
    region.Nodup ∧ ∀ c, c ∈ region → c < m.M := by
  unfold checkRegion at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hnod, hbnd⟩
  refine ⟨of_decide_eq_true hnod, ?_⟩
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp hbnd c hc)

def checkLeaf (lv : LevelData) (m : MergedData) (comp mask : Nat) (nfa : NFA) : Bool :=
  (comp < m.M) &&
  checkVisMask m [comp] mask &&
  checkNFAWF nfa &&
  (nfa.start == lv.initAt (m.canonAt comp)) &&
  (nfa.start <= 2) &&
  nfa.acceptAt (lv.target 0 (m.canonAt comp)) &&
  (lv.target 0 (m.canonAt comp) <= 2) &&
  allRange m.M (fun a =>
    allRange 2 (fun p =>
      allRange 3 (fun s =>
        let lab := labelForMask m mask a p
        if a = comp then
          (if s = 0 then true else nfa.edgeB s lab (s - 1))
        else if comp ∈ m.out p a then
          nfa.edgeB s lab (min 2 (s + 1))
        else true)))

theorem checkLeaf_sound {lv : LevelData} {m : MergedData}
    {comp mask : Nat} {nfa : NFA}
    (h : checkLeaf lv m comp mask nfa = true) :
    ValidNode lv m (.leaf comp mask nfa) := by
  unfold ValidNode
  unfold checkLeaf at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hcomp, hvis, hwf, hstartEq, hstartLe, hacc, htgtLe, hedgeAll⟩
  refine ⟨of_decide_eq_true hcomp, checkVisMask_sound hvis, checkNFAWF_sound hwf,
    beq_iff_eq.mp hstartEq, of_decide_eq_true hstartLe, hacc, of_decide_eq_true htgtLe, ?_⟩
  intro a haM p hp s hs3
  have ha' := allRange_sound hedgeAll a haM
  have hp2 : p < 2 := by rcases hp with rfl | rfl <;> omega
  have hp' := allRange_sound ha' p hp2
  have hs' := allRange_sound hp' s hs3
  constructor
  · intro haeq hsne
    have hcond : a = comp := haeq
    simp only [hcond, if_true, hsne, if_false] at hs'
    simpa [haeq] using (NFA.edgeB_iff).mp hs'
  · intro hane hout
    have hnota : ¬ a = comp := hane
    have houtb : comp ∈ m.out p a := hout
    simp only [hnota, if_false, houtb, if_true] at hs'
    exact (NFA.edgeB_iff).mp hs'

def checkPairTable (pairs dense : Array Nat) (nL nR : Nat) : Bool :=
  allRange pairs.size (fun i =>
    let code := pairs.getD i 0
    (code / nR < nL) &&
    (code % nR < nR) &&
    (dense.getD code 0 == i + 1)) &&
  allRange (nL * nR) (fun code =>
    let v := dense.getD code 0
    (v == 0) ||
    (let j := v - 1
     (j < pairs.size) && (pairs.getD j 0 == code)))

theorem checkPairTable_sound {pairs dense : Array Nat} {nL nR : Nat}
    (h : checkPairTable pairs dense nL nR = true) :
    PairTableValid pairs dense nL nR := by
  unfold checkPairTable at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h1, h2⟩
  constructor
  · intro i hi
    have hb := allRange_sound h1 i hi
    simp only [Bool.and_eq_true, and_assoc] at hb
    rcases hb with ⟨hql, hqr, hd⟩
    exact ⟨of_decide_eq_true hql, of_decide_eq_true hqr, beq_iff_eq.mp hd⟩
  · intro code hcode
    have hb := allRange_sound h2 code hcode
    simp only [Bool.or_eq_true] at hb
    dsimp only
    intro hvne
    rcases hb with hv0 | hrest
    · exact absurd (beq_iff_eq.mp hv0) hvne
    · simp only [Bool.and_eq_true, and_assoc] at hrest
      rcases hrest with ⟨hj, hp⟩
      refine ⟨dense.getD code 0 - 1, of_decide_eq_true hj, beq_iff_eq.mp hp, ?_⟩
      have hvpos : 0 < dense.getD code 0 := Nat.pos_of_ne_zero hvne
      omega
def edgeTargetCode (e : Nat × Nat × Nat) (nR : Nat) : Nat :=
  e.2.1 * nR + e.2.2

def checkEdgeTarget (pairs dense : Array Nat) (nR : Nat)
    (e : Nat × Nat × Nat) : Bool :=
  let v := dense.getD (edgeTargetCode e nR) 0
  let j := v - 1
  (v != 0) && (j < pairs.size) && (pairs.getD j 0 == edgeTargetCode e nR)

theorem checkEdgeTarget_sound {pairs dense : Array Nat} {nR : Nat}
    {e : Nat × Nat × Nat} (h : checkEdgeTarget pairs dense nR e = true) :
    let v := dense.getD (edgeTargetCode e nR) 0
    let j := v - 1
    v ≠ 0 ∧ j < pairs.size ∧ pairs.getD j 0 = edgeTargetCode e nR := by
  unfold checkEdgeTarget at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hv, hj, hp⟩
  refine ⟨bne_iff_ne.mp hv, of_decide_eq_true hj, beq_iff_eq.mp hp⟩

def checkEdgeDead (pairs dense : Array Nat) (rel : Array (List Nat))
    (nR : Nat) (e : Nat × Nat × Nat) : Bool :=
  checkEdgeTarget pairs dense nR e &&
  (rel.getD (dense.getD (edgeTargetCode e nR) 0 - 1) [] == [])

theorem checkEdgeDead_sound {pairs dense : Array Nat} {rel : Array (List Nat)}
    {nR : Nat} {e : Nat × Nat × Nat}
    (h : checkEdgeDead pairs dense rel nR e = true) :
    let v := dense.getD (edgeTargetCode e nR) 0
    let j := v - 1
    v ≠ 0 ∧ j < pairs.size ∧ pairs.getD j 0 = edgeTargetCode e nR ∧
      rel.getD j [] = [] := by
  unfold checkEdgeDead at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨ht, hempty⟩
  rcases checkEdgeTarget_sound ht with ⟨hv, hj, hp⟩
  refine ⟨hv, hj, hp, beq_iff_eq.mp hempty⟩

def checkEdgeSim (parent : Node) (pairs dense : Array Nat)
    (rel : Array (List Nat)) (ri : List Nat) (nR : Nat)
    (e : Nat × Nat × Nat) : Bool :=
  checkEdgeTarget pairs dense nR e &&
  ((rel.getD (dense.getD (edgeTargetCode e nR) 0 - 1) [] == []) ||
    ri.all (fun pst =>
      (rel.getD (dense.getD (edgeTargetCode e nR) 0 - 1) []).any
        (fun pnext => parent.nfa.edgeB pst e.1 pnext)))

theorem checkEdgeSim_sound {parent : Node} {pairs dense : Array Nat}
    {rel : Array (List Nat)} {ri : List Nat} {nR : Nat}
    {e : Nat × Nat × Nat}
    (h : checkEdgeSim parent pairs dense rel ri nR e = true) :
    let v := dense.getD (edgeTargetCode e nR) 0
    let j := v - 1
    v ≠ 0 ∧ j < pairs.size ∧ pairs.getD j 0 = edgeTargetCode e nR ∧
      (rel.getD j [] ≠ [] →
        ∀ pst, pst ∈ ri →
          ∃ pnext, pnext ∈ rel.getD j [] ∧ parent.nfa.edge pst e.1 pnext) := by
  unfold checkEdgeSim at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨ht, hcond⟩
  rcases checkEdgeTarget_sound ht with ⟨hv, hj, hp⟩
  refine ⟨hv, hj, hp, ?_⟩
  intro hrelNe pst hpst
  simp only [Bool.or_eq_true] at hcond
  rcases hcond with hempty | hall
  · have hEq := beq_iff_eq.mp hempty
    exact absurd hEq hrelNe
  · have hiAll := List.all_eq_true.mp hall pst hpst
    rcases List.any_eq_true.mp hiAll with ⟨pnext, hpnext, hedgeB⟩
    exact ⟨pnext, hpnext, (NFA.edgeB_iff).mp hedgeB⟩

def checkRelPair (m : MergedData) (parent left right : Node)
    (pairs dense : Array Nat) (rel : Array (List Nat)) (i : Nat) : Bool :=
  let nL := left.nfa.n
  let nR := right.nfa.n
  let code := pairs.getD i 0
  let qL := code / nR
  let qR := code % nR
  let ri := rel.getD i []
  let acc := left.nfa.acceptAt qL && right.nfa.acceptAt qR
  let edges := rawProjEdgesMask m parent.visMask left right qL qR
  (qL < nL) &&
  (qR < right.nfa.n) &&
  ((!acc) || ((!(ri == [])) && ri.all (fun q => parent.nfa.acceptAt q))) &&
  ((!(ri == [])) || ((!acc) &&
    edges.all (fun e => checkEdgeDead pairs dense rel nR e))) &&
  edges.all (fun e => checkEdgeSim parent pairs dense rel ri nR e)

def checkRel (m : MergedData) (parent left right : Node)
    (pairs dense : Array Nat) (rel : Array (List Nat)) : Bool :=
  let nL := left.nfa.n
  let nR := right.nfa.n
  let sc := left.nfa.start * nR + right.nfa.start
  let v := dense.getD sc 0
  let j := v - 1
  (rel.size == pairs.size) &&
  checkPairTable pairs dense nL nR &&
  ((v != 0) && (j < pairs.size) && (pairs.getD j 0 == sc) &&
    (rel.getD j []).contains parent.nfa.start) &&
  allRange pairs.size (fun i => checkRelPair m parent left right pairs dense rel i)

theorem checkRelPair_sound {m : MergedData} {parent left right : Node}
    {pairs dense : Array Nat} {rel : Array (List Nat)} {i : Nat}
    (h : checkRelPair m parent left right pairs dense rel i = true) :
    let nL := left.nfa.n
    let nR := right.nfa.n
    let code := pairs.getD i 0
    let qL := code / nR
    let qR := code % nR
    let ri := rel.getD i []
    let acc := left.nfa.acceptAt qL && right.nfa.acceptAt qR
    qL < nL ∧ qR < nR ∧
    (acc = true → ri ≠ [] ∧ ∀ q, q ∈ ri → parent.nfa.acceptAt q = true) ∧
    (ri = [] → acc = false ∧
      ∀ e, e ∈ rawProjEdgesMask m parent.visMask left right qL qR →
        let v := dense.getD (edgeTargetCode e nR) 0
        let j := v - 1
        v ≠ 0 ∧ j < pairs.size ∧ pairs.getD j 0 = edgeTargetCode e nR ∧
          rel.getD j [] = []) ∧
    (∀ e, e ∈ rawProjEdgesMask m parent.visMask left right qL qR →
      let v := dense.getD (edgeTargetCode e nR) 0
      let j := v - 1
      v ≠ 0 ∧ j < pairs.size ∧ pairs.getD j 0 = edgeTargetCode e nR ∧
        (rel.getD j [] ≠ [] →
          ∀ pst, pst ∈ ri →
            ∃ pnext, pnext ∈ rel.getD j [] ∧ parent.nfa.edge pst e.1 pnext)) := by
  unfold checkRelPair at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hqL, hqR, haccImp, hdeadImp, hsimAll⟩
  refine ⟨of_decide_eq_true hqL, of_decide_eq_true hqR, ?_, ?_, ?_⟩
  · intro haccTrue
    simp only [Bool.or_eq_true] at haccImp
    rcases haccImp with hnotAcc | hrest
    · rw [haccTrue] at hnotAcc
      exact Bool.noConfusion hnotAcc
    · simp only [Bool.and_eq_true, and_assoc] at hrest
      rcases hrest with ⟨hne, hall⟩
      constructor
      · intro hnil
        rw [hnil] at hne
        exact Bool.noConfusion hne
      · intro q hq
        exact List.all_eq_true.mp hall q hq
  · intro hrinil
    rw [hrinil] at hdeadImp
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at hdeadImp
    simp only [Bool.and_eq_true, and_assoc] at hdeadImp
    rcases hdeadImp with ⟨hnotAcc, hall⟩
    constructor
    · cases hb : (left.nfa.acceptAt (pairs.getD i 0 / right.nfa.n) &&
          right.nfa.acceptAt (pairs.getD i 0 % right.nfa.n)) with
      | false => rfl
      | true =>
          rw [hb] at hnotAcc
          simp at hnotAcc
    · intro e he
      have hce := List.all_eq_true.mp hall e he
      exact checkEdgeDead_sound hce
  · intro e he
    have hce := List.all_eq_true.mp hsimAll e he
    exact checkEdgeSim_sound hce

theorem checkRel_sound {lv : LevelData} {m : MergedData}
    {parent left right : Node} {pairs dense : Array Nat}
    {rel : Array (List Nat)}
    (h : checkRel m parent left right pairs dense rel = true) :
    RelTableValid lv m parent left right pairs dense rel := by
  unfold checkRel at h
  dsimp only at h
  have hper : allRange pairs.size
      (fun i => checkRelPair m parent left right pairs dense rel i) = true :=
    (bool_and_true.mp h).2
  have hstart : ((dense.getD (left.nfa.start * right.nfa.n + right.nfa.start) 0 != 0) &&
      (dense.getD (left.nfa.start * right.nfa.n + right.nfa.start) 0 - 1 < pairs.size) &&
      (pairs.getD (dense.getD (left.nfa.start * right.nfa.n + right.nfa.start) 0 - 1) 0 ==
        left.nfa.start * right.nfa.n + right.nfa.start) &&
      (rel.getD (dense.getD (left.nfa.start * right.nfa.n + right.nfa.start) 0 - 1) []).contains
        parent.nfa.start) = true :=
    (bool_and_true.mp (bool_and_true.mp h).1).2
  have hpairabool : checkPairTable pairs dense left.nfa.n right.nfa.n = true := by
    have hrest := (bool_and_true.mp (bool_and_true.mp h).1).1
    exact (bool_and_true.mp hrest).2
  have hrelSize : (rel.size == pairs.size) = true := by
    have hrest := (bool_and_true.mp (bool_and_true.mp h).1).1
    exact (bool_and_true.mp hrest).1
  unfold RelTableValid
  dsimp only
  have hs1 := (bool_and_true.mp hstart).1
  have hcontains := (bool_and_true.mp hstart).2
  have hs2 := (bool_and_true.mp hs1).1
  have hpj := (bool_and_true.mp hs1).2
  have hv := (bool_and_true.mp hs2).1
  have hj := (bool_and_true.mp hs2).2
  refine ⟨beq_iff_eq.mp hrelSize, checkPairTable_sound hpairabool, ?_, ?_⟩
  · refine ⟨bne_iff_ne.mp hv, of_decide_eq_true hj, beq_iff_eq.mp hpj,
      List.contains_iff_mem.mp hcontains⟩
  · intro i hi
    exact checkRelPair_sound (allRange_sound hper i hi)


def checkPartition (m : MergedData) (region leftRegion rightRegion : List Nat) : Bool :=
  allRange m.M (fun c =>
    (region.contains c) == (leftRegion.contains c || rightRegion.contains c)) &&
  leftRegion.all (fun c => !(rightRegion.contains c))

theorem checkPartition_sound {m : MergedData} {region leftRegion rightRegion : List Nat}
    (h : checkPartition m region leftRegion rightRegion = true) :
    (∀ c, c < m.M →
      (c ∈ region ↔ c ∈ leftRegion ∨ c ∈ rightRegion)) ∧
    (∀ c, c ∈ leftRegion → c ∉ rightRegion) := by
  unfold checkPartition at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hiff, hdisj⟩
  constructor
  · intro c hc
    have hb := allRange_sound hiff c hc
    have heq : region.contains c = (leftRegion.contains c || rightRegion.contains c) :=
      beq_iff_eq.mp hb
    constructor
    · intro hmem
      have htrue : region.contains c = true := List.contains_iff_mem.mpr hmem
      rw [heq] at htrue
      rcases Bool.or_eq_true _ _ |>.mp htrue with hl | hr
      · exact Or.inl (List.contains_iff_mem.mp hl)
      · exact Or.inr (List.contains_iff_mem.mp hr)
    · intro hmem
      have htrue : (leftRegion.contains c || rightRegion.contains c) = true := by
        rw [Bool.or_eq_true]
        rcases hmem with hl | hr
        · exact Or.inl (List.contains_iff_mem.mpr hl)
        · exact Or.inr (List.contains_iff_mem.mpr hr)
      rw [← heq] at htrue
      exact List.contains_iff_mem.mp htrue
  · intro c hcl
    have hb := List.all_eq_true.mp hdisj c hcl
    -- hb : (!(rightRegion.contains c)) = true
    intro hcr
    have htrue : rightRegion.contains c = true := List.contains_iff_mem.mpr hcr
    rw [htrue] at hb
    exact Bool.noConfusion hb

def checkNode (lv : LevelData) (m : MergedData) : Node → Bool
  | .leaf comp mask nfa => checkLeaf lv m comp mask nfa
  | .node region mask left right nfa pairs dense rel =>
      checkRegion m region &&
      checkVisMask m region mask &&
      checkNode lv m left &&
      checkNode lv m right &&
      checkPartition m region left.region right.region &&
      checkNFAWF nfa &&
      checkRel m (.node region mask left right nfa pairs dense rel)
        left right pairs dense rel

theorem checkNode_sound {lv : LevelData} {m : MergedData} :
    ∀ (node : Node), checkNode lv m node = true → ValidNode lv m node := by
  intro node
  induction node with
  | leaf comp mask nfa =>
      intro h
      dsimp only [checkNode] at h
      exact checkLeaf_sound h
  | node region mask left right nfa pairs dense rel ihL ihR =>
      intro h
      dsimp only [checkNode] at h
      have hrel := (bool_and_true.mp h).2
      have h1 := (bool_and_true.mp h).1
      have hwf := (bool_and_true.mp h1).2
      have h2 := (bool_and_true.mp h1).1
      have hpart := (bool_and_true.mp h2).2
      have h3 := (bool_and_true.mp h2).1
      have hRbool := (bool_and_true.mp h3).2
      have h4 := (bool_and_true.mp h3).1
      have hLbool := (bool_and_true.mp h4).2
      have h5 := (bool_and_true.mp h4).1
      have hvis := (bool_and_true.mp h5).2
      have hreg := (bool_and_true.mp h5).1
      rcases checkRegion_sound hreg with ⟨hregNodup, hregBound⟩
      have hvisValid := checkVisMask_sound hvis
      have hvalidL : ValidNode lv m left := ihL hLbool
      have hvalidR : ValidNode lv m right := ihR hRbool
      rcases checkPartition_sound hpart with ⟨hpartIff, hdisj⟩
      have hbL := ValidNode.regionBound hvalidL
      have hbR := ValidNode.regionBound hvalidR
      have hpartAll : ∀ c, c ∈ region ↔ c ∈ left.region ∨ c ∈ right.region := by
        intro c
        by_cases hcM : c < m.M
        · exact hpartIff c hcM
        · have hnReg : c ∉ region := fun hm => hcM (hregBound c hm)
          have hnL : c ∉ left.region := fun hm => hcM (hbL c hm)
          have hnR : c ∉ right.region := fun hm => hcM (hbR c hm)
          constructor
          · intro hm; exact absurd hm hnReg
          · intro hm; rcases hm with hl | hr
            · exact absurd hl hnL
            · exact absurd hr hnR
      have hwfP := checkNFAWF_sound hwf
      have hrelValid := checkRel_sound (lv := lv) hrel
      unfold ValidNode
      exact ⟨hregNodup, hregBound, hvisValid, hvalidL, hvalidR,
        hpartAll, hdisj, hwfP, hrelValid⟩

def checkRootRow (m : MergedData) (left right : Node) (words : Array Nat)
    (qL qR : Nat) : Bool :=
  let b0 := getBit words (rootStateId right.nfa.n qL qR 0)
  let b1 := getBit words (rootStateId right.nfa.n qL qR 1)
  let acc := left.nfa.acceptAt qL && right.nfa.acceptAt qR
  ((!acc) || ((!b0) && (!b1))) &&
  (rawProdEdges m left right qL qR).all (fun e =>
    let par := e.1 % 2
    let src := if par = 0 then b0 else b1
    let next := if par = 0
      then getBit words (rootStateId right.nfa.n e.2.1 e.2.2 1)
      else getBit words (rootStateId right.nfa.n e.2.1 e.2.2 0)
    (!src) || next)

def checkRoot (m : MergedData) (left right : Node) (words : Array Nat) : Bool :=
  (words.size == rootRequiredWords left.nfa.n right.nfa.n) &&
  getBit words (rootStateId right.nfa.n left.nfa.start right.nfa.start 0) &&
  allRange left.nfa.n (fun qL =>
    allRange right.nfa.n (fun qR => checkRootRow m left right words qL qR))

def checkTop (lv : LevelData) (m : MergedData) (left right : Node)
    (words : Array Nat) : Bool :=
  checkNode lv m left &&
  checkNode lv m right &&
  allRange m.M (fun c => left.region.contains c || right.region.contains c) &&
  left.region.all (fun c => !(right.region.contains c)) &&
  checkRoot m left right words

theorem bool_false_of_not_true_b {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

theorem bool_not_true_of_false_b {b : Bool} (h : b = false) : (!b) = true := by
  cases b <;> simp_all

theorem checkRootRow_sound {m : MergedData} {left right : Node}
    {words : Array Nat} {qL qR : Nat}
    (h : checkRootRow m left right words qL qR = true) :
    let b0 := getBit words (rootStateId right.nfa.n qL qR 0)
    let b1 := getBit words (rootStateId right.nfa.n qL qR 1)
    ((left.nfa.acceptAt qL && right.nfa.acceptAt qR) = true → b0 = false ∧ b1 = false) ∧
    (b0 = true → ∀ e, e ∈ rawProdEdges m left right qL qR → e.1 % 2 = 0 →
      getBit words (rootStateId right.nfa.n e.2.1 e.2.2 1) = true) ∧
    (b1 = true → ∀ e, e ∈ rawProdEdges m left right qL qR → e.1 % 2 = 1 →
      getBit words (rootStateId right.nfa.n e.2.1 e.2.2 0) = true) := by
  unfold checkRootRow at h
  dsimp only at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨haccCond, hedges⟩
  refine ⟨?_, ?_, ?_⟩
  · intro haccT
    have hcc := haccCond
    rw [haccT] at hcc
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, and_assoc] at hcc
    exact ⟨bool_false_of_not_true_b hcc.1, bool_false_of_not_true_b hcc.2⟩
  · intro hb0 e he hpar
    have hrow := List.all_eq_true.mp hedges e he
    simp only [hpar, if_true] at hrow
    rw [hb0] at hrow
    simpa using hrow
  · intro hb1 e he hpar
    have hrow := List.all_eq_true.mp hedges e he
    have hne : ¬ e.1 % 2 = 0 := by omega
    simp only [hne, if_false] at hrow
    rw [hb1] at hrow
    simpa using hrow

theorem checkRoot_sound {m : MergedData} {left right : Node} {words : Array Nat}
    (h : checkRoot m left right words = true) :
    RootInvariant m left right words := by
  unfold checkRoot at h
  have hrows := (bool_and_true.mp h).2
  have h1 := (bool_and_true.mp h).1
  have hstart := (bool_and_true.mp h1).2
  have hsize := (bool_and_true.mp h1).1
  refine ⟨beq_iff_eq.mp hsize, hstart, ?_⟩
  intro qL hqL qR hqR pe hp hbit
  have hrow := allRange_sound (allRange_sound hrows qL hqL) qR hqR
  have hrowS := checkRootRow_sound hrow
  rcases hrowS with ⟨haccRule, hb0Rule, hb1Rule⟩
  constructor
  · cases hacc : (left.nfa.acceptAt qL && right.nfa.acceptAt qR) with
    | false => rfl
    | true =>
        have hbf := haccRule hacc
        rcases hp with rfl | rfl
        · have hbit0 : getBit words (rootStateId right.nfa.n qL qR 0) = true := hbit
          rw [hbf.1] at hbit0
          exact Bool.noConfusion hbit0
        · have hbit1 : getBit words (rootStateId right.nfa.n qL qR 1) = true := hbit
          rw [hbf.2] at hbit1
          exact Bool.noConfusion hbit1
  · intro e he hpar
    rcases hp with rfl | rfl
    · have hb0 : getBit words (rootStateId right.nfa.n qL qR 0) = true := hbit
      have hres := hb0Rule hb0 e he hpar
      simpa using hres
    · have hb1 : getBit words (rootStateId right.nfa.n qL qR 1) = true := hbit
      have hres := hb1Rule hb1 e he hpar
      simpa using hres

theorem checkTop_sound {lv : LevelData} {m : MergedData}
    {left right : Node} {words : Array Nat}
    (h : checkTop lv m left right words = true) :
    ValidTop lv m left right ∧ RootInvariant m left right words := by
  unfold checkTop at h
  have hroot := (bool_and_true.mp h).2
  have h4 := (bool_and_true.mp h).1
  have hdisjB := (bool_and_true.mp h4).2
  have h3 := (bool_and_true.mp h4).1
  have hcovB := (bool_and_true.mp h3).2
  have h2 := (bool_and_true.mp h3).1
  have hRbool := (bool_and_true.mp h2).2
  have hLbool := (bool_and_true.mp h2).1
  have hvalidL := checkNode_sound left hLbool
  have hvalidR := checkNode_sound right hRbool
  have hbL := ValidNode.regionBound hvalidL
  have hbR := ValidNode.regionBound hvalidR
  have hpart : ∀ c, c < m.M ↔ c ∈ left.region ∨ c ∈ right.region := by
    intro c
    constructor
    · intro hcM
      have hb := allRange_sound hcovB c hcM
      rw [Bool.or_eq_true] at hb
      rcases hb with hl | hr
      · exact Or.inl (List.contains_iff_mem.mp hl)
      · exact Or.inr (List.contains_iff_mem.mp hr)
    · intro hmem
      rcases hmem with hl | hr
      · exact hbL c hl
      · exact hbR c hr
  have hdisj : ∀ c, c ∈ left.region → c ∉ right.region := by
    intro c hcl hcr
    have hb := List.all_eq_true.mp hdisjB c hcl
    have htrue : right.region.contains c = true := List.contains_iff_mem.mpr hcr
    rw [htrue] at hb
    exact Bool.noConfusion hb
  refine ⟨⟨hvalidL, hvalidR, hpart, hdisj⟩, checkRoot_sound hroot⟩

/-! ## Certificate parsing and annotation -/

def tokenizeBytes (b : ByteArray) : Nat → Nat → Nat → Bool → List Nat → List Nat
  | 0, _, cur, has, acc => if has then (cur :: acc).reverse else acc.reverse
  | fuel + 1, pos, cur, has, acc =>
      if pos < b.size then
        let c := (b.get! pos).toNat
        if 48 ≤ c ∧ c ≤ 57 then
          tokenizeBytes b fuel (pos + 1) (cur * 10 + (c - 48)) true acc
        else if has then
          tokenizeBytes b fuel (pos + 1) 0 false (cur :: acc)
        else
          tokenizeBytes b fuel (pos + 1) 0 false acc
      else
        if has then (cur :: acc).reverse else acc.reverse

def tokenize (s : String) : List Nat :=
  let b := s.toUTF8
  tokenizeBytes b (b.size + 1) 0 0 false []

def parseNatList : Nat → List Nat → Option (List Nat × List Nat)
  | 0, ts => some ([], ts)
  | k + 1, [] => none
  | k + 1, x :: xs =>
      match parseNatList k xs with
      | some (r, rest) => some (x :: r, rest)
      | none => none

def parsePairList : Nat → List Nat → Option (List (Nat × Nat) × List Nat)
  | 0, ts => some ([], ts)
  | k + 1, ts =>
      match ts with
      | l :: t :: xs =>
          match parsePairList k xs with
          | some (r, rest) => some ((l, t) :: r, rest)
          | none => none
      | _ => none

def parseRows : Nat → List Nat → Option (List (List (Nat × Nat)) × List Nat)
  | 0, ts => some ([], ts)
  | k + 1, ts =>
      match ts with
      | deg :: rest =>
          match parsePairList deg rest with
          | some (row, rest1) =>
              match parseRows k rest1 with
              | some (rows, rest2) => some (row :: rows, rest2)
              | none => none
          | none => none
      | [] => none

def parseNFA (ts : List Nat) : Option (NFA × List Nat) :=
  match ts with
  | n :: start :: acLen :: rest =>
      match parseNatList acLen rest with
      | some (accList, rest1) =>
          match parseRows n rest1 with
          | some (rows, rest2) =>
              let accept := Array.mk ((List.range n).map (fun i => accList.contains i))
              some (⟨n, start, accept, Array.mk rows⟩, rest2)
          | none => none
      | none => none
  | _ => none

def parseRel : Nat → List Nat → Option (List (List Nat) × List Nat)
  | 0, ts => some ([], ts)
  | k + 1, ts =>
      match ts with
      | deg :: rest =>
          match parseNatList deg rest with
          | some (row, rest1) =>
              match parseRel k rest1 with
              | some (rows, rest2) => some (row :: rows, rest2)
              | none => none
          | none => none
      | [] => none

def parseNode (fuel : Nat) (ts : List Nat) : Option (Node × List Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match ts with
      | tag :: rest =>
          if tag = 0 then
            match rest with
            | comp :: rest1 =>
                match parseNFA rest1 with
                | some (nfa, rest2) => some (.leaf comp 0 nfa, rest2)
                | none => none
            | _ => none
          else if tag = 1 then
            match rest with
            | rlen :: rest1 =>
                match parseNatList rlen rest1 with
                | some (region, rest2) =>
                    match parseNode f rest2 with
                    | some (left, rest3) =>
                        match parseNode f rest3 with
                        | some (right, rest4) =>
                            match parseNFA rest4 with
                            | some (nfa, rest5) =>
                                match rest5 with
                                | plen :: rest6 =>
                                    match parseNatList plen rest6 with
                                    | some (pairsList, rest7) =>
                                        match rest7 with
                                        | dlen :: rest8 =>
                                            match parseNatList dlen rest8 with
                                            | some (denseList, rest9) =>
                                                match rest9 with
                                                | rlen2 :: rest10 =>
                                                    match parseRel rlen2 rest10 with
                                                    | some (relList, rest11) =>
                                                        some (.node region 0 left right nfa
                                                          (Array.mk pairsList)
                                                          (Array.mk denseList)
                                                          (Array.mk relList), rest11)
                                                    | none => none
                                                | _ => none
                                            | none => none
                                        | _ => none
                                    | none => none
                                | _ => none
                            | none => none
                        | none => none
                    | none => none
                | none => none
            | _ => none
          else none
      | _ => none

structure Certificate where
  left : Node
  right : Node
  words : Array Nat

def parseCert (ts : List Nat) : Option Certificate :=
  match parseNode ts.length ts with
  | none => none
  | some (left, rest1) =>
      match parseNode ts.length rest1 with
      | none => none
      | some (right, rest2) =>
          match rest2 with
          | nwords :: rest3 =>
              match parseNatList nwords rest3 with
              | some (ws, rest4) =>
                  match rest4 with
                  | [] => some ⟨left, right, Array.mk ws⟩
                  | _ => none
              | none => none
          | _ => none

def computeVisMask (m : MergedData) (region : List Nat) : Nat :=
  (List.range m.M).foldl (fun acc a =>
    let acc := if eventVisibleBool m 0 a region = true
      then acc ||| (1 <<< (2 * a)) else acc
    if eventVisibleBool m 1 a region = true
      then acc ||| (1 <<< (2 * a + 1)) else acc) 0

def annotateNode (m : MergedData) : Node → Node
  | .leaf comp _ nfa => .leaf comp (computeVisMask m [comp]) nfa
  | .node region _ left right nfa pairs dense rel =>
      .node region (computeVisMask m region)
        (annotateNode m left) (annotateNode m right)
        nfa pairs dense rel

def checkString (lv : LevelData) (m : MergedData) (s : String) : Bool :=
  match parseCert (tokenize s) with
  | none => false
  | some cert =>
      let left := annotateNode m cert.left
      let right := annotateNode m cert.right
      checkTop lv m left right cert.words

theorem checkString_valid {lv : LevelData} {m : MergedData} {s : String}
    (h : checkString lv m s = true) :
    ∃ (left right : Node) (words : Array Nat),
      ValidTop lv m left right ∧ RootInvariant m left right words := by
  unfold checkString at h
  split at h
  · exact Bool.noConfusion h
  · rename_i cert hparse
    have hs := checkTop_sound h
    exact ⟨annotateNode m cert.left, annotateNode m cert.right, cert.words, hs.1, hs.2⟩
