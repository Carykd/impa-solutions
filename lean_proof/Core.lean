import Init

set_option autoImplicit false

/-! ## Generic finite-range Boolean checks -/

def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allRange n f && f n

theorem allRange_sound {n : Nat} {f : Nat → Bool}
    (h : allRange n f = true) : ∀ i < n, f i = true := by
  induction n with
  | zero =>
      intro i hi
      omega
  | succ n ih =>
      simp only [allRange, Bool.and_eq_true] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih h.1 i hi
      · exact h.2

theorem allRange_complete {n : Nat} {f : Nat → Bool}
    (h : ∀ i < n, f i = true) : allRange n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allRange, Bool.and_eq_true]
      exact ⟨ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)⟩

theorem allRange_true_iff {n : Nat} {f : Nat → Bool} :
    allRange n f = true ↔ ∀ i < n, f i = true :=
  ⟨allRange_sound, allRange_complete⟩

/-! ## Original level data (`solver.py`) and merged graph model -/

structure LevelData where
  N : Nat
  types : Array Nat
  init : Array Nat
  target0 : Array Nat
  target1 : Array Nat
  link : Array Int
  eff0 : Array (List Nat)
  eff1 : Array (List Nat)
  deriving Inhabited

structure MergedData where
  M : Nat
  canon : Array Nat
  rep : Array Nat
  out0 : Array (List Nat)
  out1 : Array (List Nat)
  deriving Inhabited

def LevelData.type (lv : LevelData) (i : Nat) : Nat := lv.types.getD i 0

def LevelData.initAt (lv : LevelData) (i : Nat) : Nat := lv.init.getD i 0

def LevelData.target (lv : LevelData) (p : Nat) (i : Nat) : Nat :=
  if p = 0 then lv.target0.getD i 0 else lv.target1.getD i 0

def LevelData.linkOf (lv : LevelData) (i : Nat) : Option Nat :=
  let x := lv.link.getD i (-1)
  if x < 0 then none else some x.toNat

def LevelData.eff (lv : LevelData) (p : Nat) (i : Nat) : List Nat :=
  if p = 0 then lv.eff0.getD i [] else lv.eff1.getD i []

def MergedData.canonAt (m : MergedData) (k : Nat) : Nat := m.canon.getD k 0

def MergedData.repAt (m : MergedData) (i : Nat) : Nat := m.rep.getD i 0

def MergedData.out (m : MergedData) (p : Nat) (a : Nat) : List Nat :=
  if p = 0 then m.out0.getD a [] else m.out1.getD a []

/-- Original components belonging to merged component `k`. -/
def classMembers (lv : LevelData) (m : MergedData) (k : Nat) : List Nat :=
  let c := m.canonAt k
  match lv.linkOf c with
  | none => [c]
  | some j => [c, j]

/-- Merged classes of all original effects of events on component class `k`. -/
def effClasses (lv : LevelData) (m : MergedData) (p : Nat) (k : Nat) : List Nat :=
  (classMembers lv m k).flatMap (fun i => (lv.eff p i).map (fun j => m.repAt j))

def stateSet (s : Nat → Nat) (i v : Nat) : Nat → Nat :=
  fun k => if k = i then v else s k

def boostVal (lv : LevelData) (s : Nat → Nat) (j : Nat) : Nat → Nat :=
  if lv.type j = 132 then
    match lv.linkOf j with
    | some a => stateSet (stateSet s j (min 2 (s j + 1))) a (min 2 (s a + 1))
    | none => stateSet s j (min 2 (s j + 1))
  else
    stateSet s j (min 2 (s j + 1))

def isGoal (lv : LevelData) (s : Nat → Nat) (p : Nat) : Bool :=
  allRange lv.N (fun i => s i == lv.target p i)

/-- Sequential Link-block click as in `Level.apply` (partner then self). -/
def applyLinkLoop (lv : LevelData) (s : Nat → Nat) (p : Nat) :
    List Nat → Bool → (Nat → Nat) × Bool
  | [], flag => (s, flag)
  | k :: ks, flag =>
      if s k = 0 then
        applyLinkLoop lv s p ks false
      else
        let t := stateSet s k (s k - 1)
        let t := (lv.eff p k).foldl (fun st j => boostVal lv st j) t
        applyLinkLoop lv t p ks true

/-- Exact transcription of `solver.py:Level.apply` (on states as functions). -/
def apply (lv : LevelData) (s : Nat → Nat) (p : Nat) (i : Nat) :
    (Nat → Nat) × Nat × Bool × Bool :=
  if lv.type i = 132 then
    match lv.linkOf i with
    | some a =>
        let (s', checked) := applyLinkLoop lv s p [a, i] false
        if checked then
          let p' := p ^^^ 1
          (s', p', true, isGoal lv s' p')
        else
          (s', p, false, false)
    | none => (s, p, false, false)
  else
    if s i = 0 then
      (s, p, false, false)
    else
      let t := stateSet s i (s i - 1)
      let s' := (lv.eff p i).foldl (fun st j => boostVal lv st j) t
      let p' := p ^^^ 1
      (s', p', true, isGoal lv s' p')

def isGoalMerged (lv : LevelData) (m : MergedData)
    (u : Nat → Nat) (p : Nat) : Bool :=
  allRange m.M (fun k => u k == lv.target p (m.canonAt k))

/-- One checked merged event on component `a` at parity `p`. -/
def stepMerged (lv : LevelData) (m : MergedData)
    (u : Nat → Nat) (p : Nat) (a : Nat) : Nat → Nat :=
  let ud := stateSet u a (u a - 1)
  fun k =>
    if k < m.M then
      if k ∈ m.out p a then min 2 (ud k + 1) else ud k
    else ud k

/-- Merged-level analogue of `Level.apply` for click event `a` (if checked). -/
def applyMerged (lv : LevelData) (m : MergedData)
    (u : Nat → Nat) (p : Nat) (a : Nat) :
    (Nat → Nat) × Nat × Bool × Bool :=
  if u a = 0 then
    (u, p, false, false)
  else
    let u' := stepMerged lv m u p a
    let p' := p ^^^ 1
    (u', p', true, isGoalMerged lv m u' p')

/-- State correspondence: original state is represented by merged state. -/
def StateRep (lv : LevelData) (m : MergedData)
    (s u : Nat → Nat) : Prop :=
  ∀ i, i < lv.N → s i = u (m.repAt i)

/-- Local finite conditions proving the merged graph faithfully represents the
original level semantics.  Everything is over finite component sets. -/
structure MergedValid (lv : LevelData) (m : MergedData) : Prop where
  repBound : ∀ i, i < lv.N → m.repAt i < m.M
  canonBound : ∀ k, k < m.M → m.canonAt k < lv.N ∧ m.repAt (m.canonAt k) = k
  memCover : ∀ i, i < lv.N → i ∈ classMembers lv m (m.repAt i)
  membersNodup : ∀ k, k < m.M → (classMembers lv m k).Nodup
  membersExact : ∀ k, k < m.M → ∀ i, i ∈ classMembers lv m k → i < lv.N ∧ m.repAt i = k
  initEq : ∀ i, i < lv.N → lv.initAt i = lv.initAt (m.canonAt (m.repAt i))
  targetEq : ∀ p, (p = 0 ∨ p = 1) → ∀ i, i < lv.N →
      lv.target p i = lv.target p (m.canonAt (m.repAt i))
  linkFacts : ∀ i, i < lv.N →
      (lv.type i = 132 ↔ ∃ a, lv.linkOf i = some a) ∧
      (∀ a, lv.linkOf i = some a → a < lv.N ∧ a ≠ i ∧ lv.type a = 132 ∧
          lv.linkOf a = some i ∧ m.repAt a = m.repAt i)
  effFacts : ∀ p, (p = 0 ∨ p = 1) → ∀ k, k < m.M →
      let ec := effClasses lv m p k
      ec.Nodup ∧ k ∉ ec ∧
      (∀ x, x ∈ ec ↔ x ∈ m.out p k) ∧
      (∀ x, x ∈ m.out p k → x < m.M) ∧
      (∀ i, i ∈ classMembers lv m k → ∀ j, j ∈ lv.eff p i →
          j < lv.N ∧ m.repAt j < m.M)
  effBounds : ∀ p, (p = 0 ∨ p = 1) → ∀ k, k < m.M → ∀ j, j ∈ lv.eff p k →
      j < lv.N ∧ m.repAt j < m.M

/-- Executable Boolean check for `MergedValid`. -/
def mergedOK (lv : LevelData) (m : MergedData) : Bool :=
  allRange lv.N (fun i => m.repAt i < m.M) &&
  allRange m.M (fun k => m.canonAt k < lv.N && m.repAt (m.canonAt k) == k) &&
  allRange lv.N (fun i => (classMembers lv m (m.repAt i)).contains i) &&
  allRange m.M (fun k => decide ((classMembers lv m k).Nodup)) &&
  allRange m.M (fun k =>
      (classMembers lv m k).all (fun i => i < lv.N && m.repAt i == k)) &&
  allRange lv.N (fun i =>
      lv.initAt i == lv.initAt (m.canonAt (m.repAt i))) &&
  allRange 2 (fun p =>
      allRange lv.N (fun i =>
        lv.target p i == lv.target p (m.canonAt (m.repAt i)))) &&
  allRange lv.N (fun i =>
      let hasLink := match lv.linkOf i with | some _ => true | none => false
      (lv.type i == 132) == hasLink &&
      match lv.linkOf i with
      | none => true
      | some a =>
          a != i && a < lv.N && lv.type a == 132 &&
          (match lv.linkOf a with | some b => b == i | none => false) &&
          m.repAt a == m.repAt i) &&
  allRange 2 (fun p =>
    allRange m.M (fun k =>
      let ec := effClasses lv m p k
      let out := m.out p k
      decide ec.Nodup &&
      !ec.contains k &&
      ec.all (fun x => out.contains x) &&
      out.all (fun x => ec.contains x) &&
      out.all (fun x => x < m.M) &&
      (classMembers lv m k).all (fun i =>
        (lv.eff p i).all (fun j => j < lv.N && m.repAt j < m.M)))) &&
  allRange 2 (fun p =>
    allRange m.M (fun k =>
      (lv.eff p k).all (fun j => j < lv.N && m.repAt j < m.M)))

theorem mergedOK_sound {lv : LevelData} {m : MergedData}
    (h : mergedOK lv m = true) : MergedValid lv m := by
  unfold mergedOK at h
  simp only [Bool.and_eq_true] at h
  have heffAll := h.2
  have h := h.1
  have heff := h.2
  have h := h.1
  have hlink := h.2
  have h := h.1
  have htarget := h.2
  have h := h.1
  have hinit := h.2
  have h := h.1
  have hmemAll := h.2
  have h := h.1
  have hnodup := h.2
  have h := h.1
  have hmemCov := h.2
  have h := h.1
  have hcanon := h.2
  have hrep := h.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact of_decide_eq_true (allRange_sound hrep i hi)
  · intro k hk
    have hk' := allRange_sound hcanon k hk
    simp only [Bool.and_eq_true] at hk'
    exact ⟨of_decide_eq_true hk'.1, beq_iff_eq.mp hk'.2⟩
  · intro i hi
    exact List.contains_iff_mem.mp (allRange_sound hmemCov i hi)
  · intro k hk
    exact of_decide_eq_true (allRange_sound hnodup k hk)
  · intro k hk i hmi
    have hall := allRange_sound hmemAll k hk
    have hb := List.all_eq_true.mp hall i hmi
    simp only [Bool.and_eq_true] at hb
    exact ⟨of_decide_eq_true hb.1, beq_iff_eq.mp hb.2⟩
  · intro i hi
    have hb := allRange_sound hinit i hi
    exact beq_iff_eq.mp hb
  · intro p hp i hi
    have hp2 : p < 2 := by rcases hp with rfl | rfl <;> omega
    have h1 := allRange_sound htarget p hp2
    have hb := allRange_sound h1 i hi
    exact beq_iff_eq.mp hb
  · intro i hi
    have hb0 := allRange_sound hlink i hi
    simp only [Bool.and_eq_true] at hb0
    have htype : (lv.type i == 132) = (match lv.linkOf i with | some _ => true | none => false) :=
      beq_iff_eq.mp hb0.1
    constructor
    · constructor
      · intro ht
        have ht' : (lv.type i == 132) = true := by simp [ht]
        rw [ht'] at htype
        cases hl : lv.linkOf i with
        | none => simp [hl] at htype
        | some a => exact ⟨a, rfl⟩
      · rintro ⟨a, ha⟩
        have hhl : (match lv.linkOf i with | some _ => true | none => false) = true := by
          simp [ha]
        rw [← htype] at hhl
        exact beq_iff_eq.mp hhl
    · intro a ha
      have hm := hb0.2
      rw [ha] at hm
      simp only [Bool.and_eq_true] at hm
      have hrepEq := hm.2
      have hm := hm.1
      have hla := hm.2
      have hm := hm.1
      have hta := hm.2
      have hm := hm.1
      have haN := hm.2
      have hne := hm.1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact of_decide_eq_true haN
      · intro heq
        exact (bne_iff_ne.mp hne) heq
      · exact beq_iff_eq.mp hta
      · have hlb := hla
        cases hla2 : lv.linkOf a with
        | none => simp [hla2] at hlb
        | some b =>
            have hbEq : (b == i) = true := by simpa [hla2] using hlb
            exact beq_iff_eq.mp hbEq
      · exact beq_iff_eq.mp hrepEq
  · intro p hp k hk
    have hp2 : p < 2 := by rcases hp with rfl | rfl <;> omega
    have hk1 := allRange_sound (allRange_sound heff p hp2) k hk
    simp only [Bool.and_eq_true] at hk1
    have hmemEff := hk1.2
    have hk1 := hk1.1
    have houtBound := hk1.2
    have hk1 := hk1.1
    have houtEc := hk1.2
    have hk1 := hk1.1
    have hecOut := hk1.2
    have hk1 := hk1.1
    have hnotk := hk1.2
    have hnodupEc := hk1.1
    have hEffRange : ∀ i, i ∈ classMembers lv m k → ∀ j, j ∈ lv.eff p i →
        j < lv.N ∧ m.repAt j < m.M := by
      intro i hmi j hmj
      have hb := List.all_eq_true.mp hmemEff i hmi
      have hjb := List.all_eq_true.mp hb j hmj
      simp only [Bool.and_eq_true] at hjb
      exact ⟨of_decide_eq_true hjb.1, of_decide_eq_true hjb.2⟩
    refine ⟨of_decide_eq_true hnodupEc, ?_, ?_, ?_, hEffRange⟩
    · intro hkMem
      have hcont : (effClasses lv m p k).contains k = true := List.contains_iff_mem.mpr hkMem
      rw [hcont] at hnotk
      simp at hnotk
    · intro x
      exact ⟨fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp hecOut x hx),
        fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp houtEc x hx)⟩
    · intro x hx
      have hb := List.all_eq_true.mp houtBound x hx
      exact of_decide_eq_true hb
  · intro p hp k hk j hj
    have hp2 : p < 2 := by rcases hp with rfl | rfl <;> omega
    have h1 := allRange_sound heffAll p hp2
    have h2 := allRange_sound h1 k hk
    have hb := List.all_eq_true.mp h2 j hj
    simp only [Bool.and_eq_true] at hb
    exact ⟨of_decide_eq_true hb.1, of_decide_eq_true hb.2⟩

/-! ## Basic consequences of `MergedValid` -/

theorem classMembers_len_le_two (lv : LevelData) (m : MergedData) (k : Nat) :
    (classMembers lv m k).length ≤ 2 := by
  unfold classMembers
  dsimp only
  split <;> simp

theorem mem_classMembers_iff {lv : LevelData} {m : MergedData} {k i : Nat}
    (hv : MergedValid lv m) (hk : k < m.M) :
    i ∈ classMembers lv m k ↔ i < lv.N ∧ m.repAt i = k := by
  constructor
  · intro hi
    exact hv.membersExact k hk i hi
  · rintro ⟨hi, hr⟩
    have hcov := hv.memCover i hi
    rw [hr] at hcov
    exact hcov

theorem classMembers_eq_pair_of_mem {L : List Nat} {i a : Nat}
    (hn : L.Nodup) (hlen : L.length ≤ 2) (hne : i ≠ a)
    (hi : i ∈ L) (ha : a ∈ L) :
    L = [i, a] ∨ L = [a, i] := by
  match L with
  | [] => simp at hi
  | [x] =>
      simp at hi ha
      exact absurd (hi.trans ha.symm) hne
  | [x, y] =>
      simp at hi ha
      rcases hi with rfl | rfl
      · rcases ha with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
      · rcases ha with rfl | rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
  | x :: y :: z :: rest =>
      simp at hlen

theorem classMembers_eq_single_of_unlinked {lv : LevelData} {m : MergedData}
    {i : Nat} (hv : MergedValid lv m) (hi : i < lv.N)
    (ht : lv.type i ≠ 132) :
    classMembers lv m (m.repAt i) = [i] := by
  have hk : m.repAt i < m.M := hv.repBound i hi
  have hmem : i ∈ classMembers lv m (m.repAt i) := hv.memCover i hi
  have hnoLink : lv.linkOf i = none := by
    cases hl : lv.linkOf i with
    | none => rfl
    | some a =>
        exfalso
        apply ht
        exact (hv.linkFacts i hi).1.mpr ⟨a, hl⟩
  unfold classMembers at hmem ⊢
  cases hlc : lv.linkOf (m.canonAt (m.repAt i)) with
  | none =>
      simp [hlc] at hmem ⊢
      rw [← hmem]
  | some j =>
      simp [hlc] at hmem
      have htc : m.canonAt (m.repAt i) < lv.N := (hv.canonBound (m.repAt i) hk).1
      have htypeC : lv.type (m.canonAt (m.repAt i)) = 132 :=
        (hv.linkFacts (m.canonAt (m.repAt i)) htc).1.mpr ⟨j, hlc⟩
      have htypeJ : lv.type j = 132 :=
        ((hv.linkFacts (m.canonAt (m.repAt i)) htc).2 j hlc).2.2.1
      rcases hmem with hmem | hmem
      · rw [← hmem] at htypeC
        exact absurd htypeC ht
      · rw [← hmem] at htypeJ
        exact absurd htypeJ ht

theorem classMembers_eq_pair_of_linked {lv : LevelData} {m : MergedData}
    {i a : Nat} (hv : MergedValid lv m) (hi : i < lv.N)
    (hl : lv.linkOf i = some a) :
    classMembers lv m (m.repAt i) = [i, a] ∨
    classMembers lv m (m.repAt i) = [a, i] := by
  have hk : m.repAt i < m.M := hv.repBound i hi
  have hla := (hv.linkFacts i hi).2 a hl
  rcases hla with ⟨haN, hne, hta, hlinka, hrepA⟩
  have hiMem : i ∈ classMembers lv m (m.repAt i) := hv.memCover i hi
  have haMem : a ∈ classMembers lv m (m.repAt i) := by
    apply (mem_classMembers_iff hv hk).mpr
    exact ⟨haN, hrepA⟩
  exact classMembers_eq_pair_of_mem (hv.membersNodup _ hk)
    (classMembers_len_le_two lv m _) hne.symm hiMem haMem

theorem mem_classMembers_linked_iff {lv : LevelData} {m : MergedData}
    {i a t : Nat} (hv : MergedValid lv m) (hi : i < lv.N)
    (hl : lv.linkOf i = some a) :
    t ∈ classMembers lv m (m.repAt i) ↔ t = i ∨ t = a := by
  have hka := classMembers_eq_pair_of_linked hv hi hl
  rcases hka with h | h
  · rw [h]
    simp
  · rw [h]
    simp [or_comm]

theorem boostVal_member {lv : LevelData} {m : MergedData} {s : Nat → Nat}
    {j i : Nat} (hv : MergedValid lv m) (hi : i < lv.N) (hj : j < lv.N) :
    boostVal lv s j i =
      if m.repAt j = m.repAt i then min 2 (s i + 1) else s i := by
  unfold boostVal
  by_cases htype : lv.type j = 132
  · rw [if_pos htype]
    rcases (hv.linkFacts j hj).1.mp htype with ⟨a, hla⟩
    rw [hla]
    rcases (hv.linkFacts j hj).2 a hla with
      ⟨haN, hne, hta, hlinka, hrepA⟩
    by_cases hia : i = a
    · subst i
      simp [stateSet, hrepA]
    · by_cases hij : i = j
      · subst i
        have hja : ¬ j = a := fun h => hne h.symm
        simp [stateSet, hja]
      · have hrepNe : ¬ m.repAt j = m.repAt i := by
          intro heq
          have hkM : m.repAt j < m.M := hv.repBound j hj
          have hmemI : i ∈ classMembers lv m (m.repAt j) :=
            (mem_classMembers_iff hv hkM).mpr ⟨hi, heq.symm⟩
          have hmem := (mem_classMembers_linked_iff hv hj hla).mp hmemI
          rcases hmem with rfl | rfl
          · exact hij rfl
          · exact hia rfl
        simp [stateSet, hia, hij, hrepNe]
  · rw [if_neg htype]
    unfold stateSet
    by_cases hij : i = j
    · subst i
      simp
    · have hrepNe : ¬ m.repAt j = m.repAt i := by
        intro heq
        have hkM : m.repAt j < m.M := hv.repBound j hj
        have hmemI : i ∈ classMembers lv m (m.repAt j) :=
          (mem_classMembers_iff hv hkM).mpr ⟨hi, heq.symm⟩
        have hsingle := classMembers_eq_single_of_unlinked hv hj htype
        rw [hsingle] at hmemI
        simp at hmemI
        exact hij hmemI
      simp [hij, hrepNe]

theorem boostVal_canon {lv : LevelData} {m : MergedData} {s : Nat → Nat}
    {j k : Nat} (hv : MergedValid lv m) (hj : j < lv.N) (hk : k < m.M) :
    boostVal lv s j (m.canonAt k) =
      if m.repAt j = k then min 2 (s (m.canonAt k) + 1) else s (m.canonAt k) := by
  have hc := hv.canonBound k hk
  have h := boostVal_member (s := s) hv hc.1 hj
  rw [hc.2] at h
  exact h

theorem fold_boost_member {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) (L : List Nat) (s : Nat → Nat) (i : Nat)
    (hLN : ∀ j, j ∈ L → j < lv.N)
    (hNodup : (L.map (fun j => m.repAt j)).Nodup)
    (hi : i < lv.N) :
    (L.foldl (fun st j => boostVal lv st j) s) i =
      if m.repAt i ∈ L.map (fun j => m.repAt j)
      then min 2 (s i + 1) else s i := by
  induction L generalizing s with
  | nil => simp
  | cons j js ih =>
      simp only [List.foldl_cons]
      have hNod := hNodup
      simp only [List.map_cons, List.nodup_cons] at hNod
      rcases hNod with ⟨hnotMem, hNodTail⟩
      have hLNj : j < lv.N := hLN j (by simp)
      have hLNtail : ∀ x, x ∈ js → x < lv.N := fun x hx => hLN x (by simp [hx])
      have hRest := ih (boostVal lv s j) hLNtail hNodTail
      rw [hRest]
      by_cases hTail : m.repAt i ∈ js.map (fun x => m.repAt x)
      · rw [if_pos hTail]
        have hne : ¬ m.repAt j = m.repAt i := by
          intro heq
          apply hnotMem
          rw [heq]
          exact hTail
        have hmemFull : m.repAt i ∈ (j :: js).map (fun x => m.repAt x) := by
          rcases List.mem_map.mp hTail with ⟨x, hx, hxr⟩
          exact List.mem_map.mpr ⟨x, List.mem_cons_of_mem j hx, hxr⟩
        rw [if_pos hmemFull]
        have hb := boostVal_member (s := s) hv hi hLNj
        rw [if_neg hne] at hb
        rw [hb]
      · rw [if_neg hTail]
        by_cases heq : m.repAt j = m.repAt i
        · have hmemFull : m.repAt i ∈ (j :: js).map (fun x => m.repAt x) := by
            apply List.mem_map.mpr
            exact ⟨j, by simp, heq⟩
          rw [if_pos hmemFull]
          have hb := boostVal_member (s := s) hv hi hLNj
          rw [if_pos heq] at hb
          rw [hb]
        · have hmemFull : m.repAt i ∉ (j :: js).map (fun x => m.repAt x) := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨x, hx, hxr⟩
            rcases List.mem_cons.mp hx with rfl | hxjs
            · exact heq hxr
            · exact hTail (List.mem_map.mpr ⟨x, hxjs, hxr⟩)
          rw [if_neg hmemFull]
          have hb := boostVal_member (s := s) hv hi hLNj
          rw [if_neg heq] at hb
          rw [hb]

/-! ## Goal equivalence and merged simulation -/

theorem isGoal_eq_true_iff (lv : LevelData) (s : Nat → Nat) (p : Nat) :
    isGoal lv s p = true ↔ ∀ i, i < lv.N → s i = lv.target p i := by
  unfold isGoal
  rw [allRange_true_iff]
  constructor
  · intro h i hi
    exact beq_iff_eq.mp (h i hi)
  · intro h i hi
    exact beq_iff_eq.mpr (h i hi)

theorem isGoalMerged_eq_true_iff (lv : LevelData) (m : MergedData)
    (u : Nat → Nat) (p : Nat) :
    isGoalMerged lv m u p = true ↔
      ∀ k, k < m.M → u k = lv.target p (m.canonAt k) := by
  unfold isGoalMerged
  rw [allRange_true_iff]
  constructor
  · intro h k hk
    exact beq_iff_eq.mp (h k hk)
  · intro h k hk
    exact beq_iff_eq.mpr (h k hk)

theorem isGoal_iff_of_stateRep {lv : LevelData} {m : MergedData}
    {s u : Nat → Nat} (hv : MergedValid lv m)
    (hs : StateRep lv m s u) {p : Nat} (hp : p = 0 ∨ p = 1) :
    isGoal lv s p = true ↔ isGoalMerged lv m u p = true := by
  rw [isGoal_eq_true_iff, isGoalMerged_eq_true_iff]
  constructor
  · intro h k hk
    have hc := hv.canonBound k hk
    have hg := h (m.canonAt k) hc.1
    have hr : s (m.canonAt k) = u (m.repAt (m.canonAt k)) := hs _ hc.1
    rw [hc.2] at hr
    rw [← hr]
    exact hg
  · intro h i hi
    have hr := hs i hi
    have hg := h (m.repAt i) (hv.repBound i hi)
    have ht := hv.targetEq p hp i hi
    rw [hr, hg, ht]

theorem effClasses_eq_of_unlinked {lv : LevelData} {m : MergedData}
    {i : Nat} (hv : MergedValid lv m) (hi : i < lv.N)
    (ht : lv.type i ≠ 132) (p : Nat) :
    effClasses lv m p (m.repAt i) =
      (lv.eff p i).map (fun j => m.repAt j) := by
  unfold effClasses
  rw [classMembers_eq_single_of_unlinked hv hi ht]
  simp

theorem effClasses_eq_linked {lv : LevelData} {m : MergedData}
    {i a : Nat} (hv : MergedValid lv m) (hi : i < lv.N)
    (hl : lv.linkOf i = some a) (p : Nat) :
    effClasses lv m p (m.repAt i) =
        (lv.eff p i).map (fun j => m.repAt j) ++
        (lv.eff p a).map (fun j => m.repAt j) ∨
    effClasses lv m p (m.repAt i) =
        (lv.eff p a).map (fun j => m.repAt j) ++
        (lv.eff p i).map (fun j => m.repAt j) := by
  unfold effClasses
  rcases classMembers_eq_pair_of_linked hv hi hl with h | h
  · left
    rw [h]
    simp [List.append_assoc]
  · right
    rw [h]
    simp [List.append_assoc]

theorem nodup_append_parts {α : Type} {l1 l2 : List α}
    (h : (l1 ++ l2).Nodup) :
    l1.Nodup ∧ l2.Nodup ∧ ∀ x, x ∈ l1 → x ∉ l2 := by
  rw [List.nodup_append] at h
  rcases h with ⟨h1, h2, hcross⟩
  refine ⟨h1, h2, ?_⟩
  intro x hx1 hx2
  exact hcross x hx1 x hx2 rfl

theorem linked_eff_props {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) {p i a : Nat} (hi : i < lv.N)
    (hl : lv.linkOf i = some a) (hp : p = 0 ∨ p = 1) :
    let c := m.repAt i
    let Li := (lv.eff p i).map (fun j => m.repAt j)
    let La := (lv.eff p a).map (fun j => m.repAt j)
    Li.Nodup ∧ La.Nodup ∧ c ∉ Li ∧ c ∉ La ∧
    (∀ x, x ∈ Li → x ∉ La) ∧ (∀ x, x ∈ La → x ∉ Li) ∧
    (∀ x, (x ∈ Li ∨ x ∈ La) ↔ x ∈ m.out p c) ∧
    (∀ j, j ∈ lv.eff p i → j < lv.N ∧ m.repAt j < m.M) ∧
    (∀ j, j ∈ lv.eff p a → j < lv.N ∧ m.repAt j < m.M) := by
  intro c Li La
  have hiM : c < m.M := by
    dsimp only [c]; exact hv.repBound i hi
  have hEff := hv.effFacts p hp c hiM
  dsimp only at hEff
  have hNod : (effClasses lv m p c).Nodup := hEff.1
  have hEff2 := hEff.2
  have hcNot : c ∉ effClasses lv m p c := hEff2.1
  have hEff3 := hEff2.2
  have hMemOut := hEff3.1
  have hEff4 := hEff3.2
  have hOutB := hEff4.1
  have hRange := hEff4.2
  have hla := (hv.linkFacts i hi).2 a hl
  rcases hla with ⟨haN, hne, hta, hlinka, hrepA⟩
  have haMem : a ∈ classMembers lv m c := by
    apply (mem_classMembers_iff hv hiM).mpr
    exact ⟨haN, by dsimp only [c]; exact hrepA⟩
  have hiMem : i ∈ classMembers lv m c := by
    dsimp only [c]; exact hv.memCover i hi
  have hRangeI := hRange i hiMem
  have hRangeA := hRange a haMem
  -- unfold the encoded lists and split ec
  have hsplit := effClasses_eq_linked hv hi hl p
  dsimp only [Li, La, c] at *
  change effClasses lv m p (m.repAt i) =
      (lv.eff p i).map (fun j => m.repAt j) ++
      (lv.eff p a).map (fun j => m.repAt j) ∨
    effClasses lv m p (m.repAt i) =
      (lv.eff p a).map (fun j => m.repAt j) ++
      (lv.eff p i).map (fun j => m.repAt j) at hsplit
  have hcombine : ∀ x, (x ∈ (lv.eff p i).map (fun j => m.repAt j) ∨
      x ∈ (lv.eff p a).map (fun j => m.repAt j)) ↔ x ∈ m.out p (m.repAt i) := by
    intro x
    constructor
    · intro hx
      apply (hMemOut x).mp
      rcases hsplit with h | h <;> rw [h]
      · rcases hx with hx | hx
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ hx
      · rcases hx with hx | hx
        · exact List.mem_append_right _ hx
        · exact List.mem_append_left _ hx
    · intro hx
      have hm := (hMemOut x).mpr hx
      rcases hsplit with h | h <;> rw [h] at hm
      · rcases List.mem_append.mp hm with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases List.mem_append.mp hm with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2
  have hparts : ((lv.eff p i).map (fun j => m.repAt j)).Nodup ∧
      ((lv.eff p a).map (fun j => m.repAt j)).Nodup ∧
      (∀ x, x ∈ (lv.eff p i).map (fun j => m.repAt j) →
        x ∉ (lv.eff p a).map (fun j => m.repAt j)) ∧
      (∀ x, x ∈ (lv.eff p a).map (fun j => m.repAt j) →
        x ∉ (lv.eff p i).map (fun j => m.repAt j)) := by
    rcases hsplit with h | h
    · rw [h] at hNod
      have p1 := nodup_append_parts hNod
      rcases p1 with ⟨hn1, hn2, hcross⟩
      refine ⟨hn1, hn2, hcross, ?_⟩
      intro x hxa hxi
      exact hcross x hxi hxa
    · rw [h] at hNod
      have p2 := nodup_append_parts hNod
      rcases p2 with ⟨hna, hni, hcross⟩
      refine ⟨hni, hna, ?_, ?_⟩
      · intro x hxi hxa
        exact hcross x hxa hxi
      · exact hcross
  rcases hparts with ⟨hnI, hnA, hdisIA, hdisAI⟩
  have hcNotI : m.repAt i ∉ (lv.eff p i).map (fun j => m.repAt j) := by
    intro hm
    apply hcNot
    exact (hMemOut (m.repAt i)).mpr ((hcombine (m.repAt i)).mp (Or.inl hm))
  have hcNotA : m.repAt i ∉ (lv.eff p a).map (fun j => m.repAt j) := by
    intro hm
    apply hcNot
    exact (hMemOut (m.repAt i)).mpr ((hcombine (m.repAt i)).mp (Or.inr hm))
  refine ⟨hnI, hnA, hcNotI, hcNotA, hdisIA, hdisAI, ?_, hRangeI, hRangeA⟩
  intro x
  constructor
  · intro hx
    exact (hcombine x).mp hx
  · intro hx
    exact (hcombine x).mpr hx

theorem stepMerged_value {lv : LevelData} {m : MergedData}
    {u : Nat → Nat} {p a k : Nat} (hk : k < m.M) :
    stepMerged lv m u p a k =
      if k ∈ m.out p a
      then min 2 ((if k = a then u a - 1 else u k) + 1)
      else (if k = a then u a - 1 else u k) := by
  unfold stepMerged stateSet
  rw [if_pos hk]

theorem bool_eq_of_iff_true {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem apply_sim_unlinked {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) {s u : Nat → Nat} {p i : Nat}
    (hs : StateRep lv m s u) (hi : i < lv.N)
    (hp : p = 0 ∨ p = 1) (ht : lv.type i ≠ 132) :
    let A := apply lv s p i
    let B := applyMerged lv m u p (m.repAt i)
    A.2.2.1 = B.2.2.1 ∧ A.2.1 = B.2.1 ∧
    StateRep lv m A.1 B.1 ∧ A.2.2.2 = B.2.2.2 := by
  have hiM : m.repAt i < m.M := hv.repBound i hi
  have hEff := hv.effFacts p hp (m.repAt i) hiM
  dsimp only at hEff
  have hsingle := classMembers_eq_single_of_unlinked hv hi ht
  have hEqList : effClasses lv m p (m.repAt i) =
      (lv.eff p i).map (fun j => m.repAt j) := by
    unfold effClasses
    rw [hsingle]
    simp
  have hNod : ((lv.eff p i).map (fun j => m.repAt j)).Nodup := by
    have h := hEff.1
    rw [hEqList] at h
    exact h
  have hMemOut : ∀ x, (x ∈ (lv.eff p i).map (fun j => m.repAt j)) ↔
      x ∈ m.out p (m.repAt i) := by
    intro x
    have h := hEff.2.2.1 x
    rw [hEqList] at h
    exact h
  have hRange : ∀ j, j ∈ lv.eff p i → j < lv.N ∧ m.repAt j < m.M := by
    have hR := hEff.2.2.2.2
    intro j hj
    exact hR i (hv.memCover i hi) j hj
  have hFold (t : Nat) (htN : t < lv.N) :
      ((lv.eff p i).foldl (fun st j => boostVal lv st j)
          (stateSet s i (s i - 1))) t =
        if m.repAt t ∈ (lv.eff p i).map (fun j => m.repAt j)
        then min 2 ((stateSet s i (s i - 1)) t + 1)
        else (stateSet s i (s i - 1)) t := by
    exact fold_boost_member (lv := lv) (m := m) hv (lv.eff p i)
      (stateSet s i (s i - 1)) t (fun j hj => (hRange j hj).1) hNod htN
  have hRepIff : ∀ t, t < lv.N → (m.repAt t = m.repAt i ↔ t = i) := by
    intro t htN
    constructor
    · intro heq
      have hm := (mem_classMembers_iff hv hiM).mpr ⟨htN, heq⟩
      rw [hsingle] at hm
      simpa using hm
    · intro hti
      rw [hti]
  have hDec : ∀ t, t < lv.N →
      (stateSet s i (s i - 1)) t =
        (if m.repAt t = m.repAt i then u (m.repAt i) - 1 else u (m.repAt t)) := by
    intro t htN
    unfold stateSet
    by_cases hti : t = i
    · subst t
      simp [hs i hi]
    · have hrep : ¬ m.repAt t = m.repAt i := fun h => hti ((hRepIff t htN).mp h)
      simp [hti, hrep, hs t htN]
  have hState : StateRep lv m
      ((lv.eff p i).foldl (fun st j => boostVal lv st j)
        (stateSet s i (s i - 1)))
      (stepMerged lv m u p (m.repAt i)) := by
    intro t htN
    calc
      ((lv.eff p i).foldl (fun st j => boostVal lv st j)
          (stateSet s i (s i - 1))) t
          = (if m.repAt t ∈ (lv.eff p i).map (fun j => m.repAt j)
              then min 2 ((stateSet s i (s i - 1)) t + 1)
              else (stateSet s i (s i - 1)) t) := hFold t htN
      _ = (if m.repAt t ∈ m.out p (m.repAt i)
              then min 2 ((stateSet s i (s i - 1)) t + 1)
              else (stateSet s i (s i - 1)) t) := by
            by_cases hm : m.repAt t ∈ m.out p (m.repAt i)
            · have hm' := (hMemOut (m.repAt t)).mpr hm
              simp [hm, hm']
            · have hm' : m.repAt t ∉ (lv.eff p i).map (fun j => m.repAt j) :=
                fun h => hm ((hMemOut (m.repAt t)).mp h)
              simp [hm, hm']
      _ = (if m.repAt t ∈ m.out p (m.repAt i)
              then min 2 ((if m.repAt t = m.repAt i then u (m.repAt i) - 1
                else u (m.repAt t)) + 1)
              else (if m.repAt t = m.repAt i then u (m.repAt i) - 1
                else u (m.repAt t))) := by
            rw [hDec t htN]
      _ = stepMerged lv m u p (m.repAt i) (m.repAt t) := by
            rw [stepMerged_value (hv.repBound t htN)]
  have hp' : (p ^^^ 1) = 0 ∨ (p ^^^ 1) = 1 := by
    rcases hp with rfl | rfl <;> simp
  dsimp only [apply, applyMerged]
  rw [if_neg ht]
  by_cases hzero : s i = 0
  · have hu0 : u (m.repAt i) = 0 := by
      have hsi := hs i hi
      rw [hzero] at hsi
      exact hsi.symm
    rw [if_pos hzero, if_pos hu0]
    refine ⟨rfl, rfl, hs, rfl⟩
  · have hu0 : u (m.repAt i) ≠ 0 := by
      intro h
      apply hzero
      have hsi := hs i hi
      rw [h] at hsi
      exact hsi
    rw [if_neg hzero, if_neg hu0]
    dsimp only
    refine ⟨rfl, rfl, hState, ?_⟩
    exact bool_eq_of_iff_true (isGoal_iff_of_stateRep hv hState hp')

theorem apply_sim_linked {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) {s u : Nat → Nat} {p i : Nat}
    (hs : StateRep lv m s u) (hi : i < lv.N)
    (hp : p = 0 ∨ p = 1) (htype : lv.type i = 132) :
    let A := apply lv s p i
    let B := applyMerged lv m u p (m.repAt i)
    A.2.2.1 = B.2.2.1 ∧ A.2.1 = B.2.1 ∧
    StateRep lv m A.1 B.1 ∧ A.2.2.2 = B.2.2.2 := by
  rcases (hv.linkFacts i hi).1.mp htype with ⟨a, hla⟩
  rcases (hv.linkFacts i hi).2 a hla with
    ⟨haN, hne, hta, hlinka, hrepA⟩
  let Ls := stateSet s a (s a - 1)
  let s1 := (lv.eff p a).foldl (fun st j => boostVal lv st j) Ls
  let Ms := stateSet s1 i (s1 i - 1)
  let s2 := (lv.eff p i).foldl (fun st j => boostVal lv st j) Ms
  let uNew := stepMerged lv m u p (m.repAt i)
  have hiM : m.repAt i < m.M := hv.repBound i hi
  have hprops := linked_eff_props hv hi hla hp
  dsimp only at hprops
  rcases hprops with
    ⟨hnI, hnA, hcNotI, hcNotA, hdisIA, hdisAI, hMemOut, hRangeI, hRangeA⟩
  have hsa : s a = u (m.repAt i) := by
    have h := hs a haN
    rw [h, hrepA]
  have hsi : s i = u (m.repAt i) := hs i hi
  have hia : i ≠ a := fun h => hne h.symm
  have hFoldA : ∀ t, t < lv.N →
      s1 t = if m.repAt t ∈ (lv.eff p a).map (fun j => m.repAt j)
        then min 2 (Ls t + 1) else Ls t := by
    intro t htN
    exact fold_boost_member (lv := lv) (m := m) hv (lv.eff p a) Ls t
      (fun j hj => (hRangeA j hj).1) hnA htN
  have hFoldI : ∀ t, t < lv.N →
      s2 t = if m.repAt t ∈ (lv.eff p i).map (fun j => m.repAt j)
        then min 2 (Ms t + 1) else Ms t := by
    intro t htN
    exact fold_boost_member (lv := lv) (m := m) hv (lv.eff p i) Ms t
      (fun j hj => (hRangeI j hj).1) hnI htN
  have hS1i : s1 i = s i := by
    rw [hFoldA i hi, if_neg hcNotA]
    dsimp only [Ls, stateSet]
    simp [hia]
  have hcNotOut : m.repAt i ∉ m.out p (m.repAt i) := by
    intro hout
    have hm := (hMemOut (m.repAt i)).mpr hout
    rcases hm with hmLI | hmLA
    · exact hcNotI hmLI
    · exact hcNotA hmLA
  have hState : StateRep lv m s2 uNew := by
    intro t htN
    by_cases hti : t = i
    · subst t
      rw [hFoldI i hi, if_neg hcNotI]
      dsimp only [Ms, stateSet, uNew]
      rw [if_pos rfl, hS1i, hsi, stepMerged_value hiM]
      simp [hcNotOut]
    · by_cases hta_t : t = a
      · subst t
        have hnotLi : m.repAt a ∉ (lv.eff p i).map (fun j => m.repAt j) := by
          rw [hrepA]
          exact hcNotI
        rw [hFoldI a haN, if_neg hnotLi]
        have hMsA : (stateSet s1 i (s1 i - 1)) a = s1 a := by
          unfold stateSet
          simp [hne]
        dsimp only [Ms]
        rw [hMsA]
        have hnotLa : m.repAt a ∉ (lv.eff p a).map (fun j => m.repAt j) := by
          rw [hrepA]
          exact hcNotA
        rw [hFoldA a haN, if_neg hnotLa]
        have hLsA : Ls a = s a - 1 := by
          dsimp only [Ls, stateSet]
          simp
        rw [hLsA, hsa]
        dsimp only [uNew]
        rw [hrepA, stepMerged_value hiM]
        simp [hcNotOut]
      · have hkc : m.repAt t ≠ m.repAt i := by
          intro heq
          have hm : t ∈ classMembers lv m (m.repAt i) :=
            (mem_classMembers_iff hv hiM).mpr ⟨htN, heq⟩
          have hm2 := (mem_classMembers_linked_iff hv hi hla).mp hm
          rcases hm2 with h | h
          · exact hti h
          · exact hta_t h
        have hMs_t : (stateSet s1 i (s1 i - 1)) t = s1 t := by
          unfold stateSet
          simp [hti]
        have hLs_t : Ls t = u (m.repAt t) := by
          have h1 : Ls t = s t := by
            dsimp only [Ls, stateSet]
            simp [hta_t]
          rw [h1, hs t htN]
        rw [hFoldI t htN]
        dsimp only [Ms]
        rw [hMs_t, hFoldA t htN, hLs_t]
        dsimp only [uNew]
        rw [stepMerged_value (hv.repBound t htN)]
        have hmemIff := hMemOut (m.repAt t)
        by_cases hA : m.repAt t ∈ (lv.eff p a).map (fun j => m.repAt j)
        · have hB : m.repAt t ∉ (lv.eff p i).map (fun j => m.repAt j) :=
            hdisAI _ hA
          have hout : m.repAt t ∈ m.out p (m.repAt i) :=
            hmemIff.mp (Or.inr hA)
          simp [hA, hB, hout, hkc]
        · by_cases hB : m.repAt t ∈ (lv.eff p i).map (fun j => m.repAt j)
          · have hout : m.repAt t ∈ m.out p (m.repAt i) :=
              hmemIff.mp (Or.inl hB)
            simp [hA, hB, hout, hkc]
          · have hout : m.repAt t ∉ m.out p (m.repAt i) := by
              intro ho
              rcases hmemIff.mpr ho with h1 | h2
              · exact hB h1
              · exact hA h2
            simp [hA, hB, hout, hkc]
  have hp' : (p ^^^ 1) = 0 ∨ (p ^^^ 1) = 1 := by
    rcases hp with rfl | rfl <;> simp
  by_cases huc : u (m.repAt i) = 0
  · have hsa0 : s a = 0 := by rw [hsa, huc]
    have hsi0 : s i = 0 := by rw [hsi, huc]
    have hloop : applyLinkLoop lv s p [a, i] false = (s, false) := by
      simp [applyLinkLoop, hsa0, hsi0]
    dsimp only [apply, applyMerged]
    rw [if_pos htype]
    simp only [hla]
    rw [hloop]
    dsimp only
    rw [if_pos huc]
    exact ⟨rfl, rfl, hs, rfl⟩
  · have hsa_ne : s a ≠ 0 := by rw [hsa]; exact huc
    have hsi_ne : s i ≠ 0 := by rw [hsi]; exact huc
    have hs1i_ne : s1 i ≠ 0 := by rw [hS1i]; exact hsi_ne
    have hs1i_ne' : ((lv.eff p a).foldl (fun st j => boostVal lv st j)
        (stateSet s a (s a - 1))) i ≠ 0 := hs1i_ne
    have hloop : applyLinkLoop lv s p [a, i] false = (s2, true) := by
      simp [applyLinkLoop, hsa_ne, hs1i_ne']
      rfl
    dsimp only [apply, applyMerged]
    rw [if_pos htype]
    simp only [hla]
    rw [hloop]
    dsimp only
    rw [if_neg huc]
    dsimp only
    refine ⟨rfl, rfl, hState, ?_⟩
    exact bool_eq_of_iff_true (isGoal_iff_of_stateRep hv hState hp')


theorem apply_sim {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) {s u : Nat → Nat} {p i : Nat}
    (hs : StateRep lv m s u) (hi : i < lv.N)
    (hp : p = 0 ∨ p = 1) :
    let A := apply lv s p i
    let B := applyMerged lv m u p (m.repAt i)
    A.2.2.1 = B.2.2.1 ∧ A.2.1 = B.2.1 ∧
    StateRep lv m A.1 B.1 ∧ A.2.2.2 = B.2.2.2 := by
  by_cases htype : lv.type i = 132
  · exact apply_sim_linked hv hs hi hp htype
  · exact apply_sim_unlinked hv hs hi hp htype

def MergedInit (lv : LevelData) (m : MergedData) : Nat → Nat :=
  fun k => lv.initAt (m.canonAt k)

theorem init_stateRep {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) :
    StateRep lv m (fun i => lv.initAt i) (MergedInit lv m) := by
  intro i hi
  unfold MergedInit
  exact hv.initEq i hi

/-- A checked merged step for click component `a` at parity `p`. -/
def MergedStep (lv : LevelData) (m : MergedData)
    (u : Nat → Nat) (p a : Nat) (u' : Nat → Nat) : Prop :=
  u a ≠ 0 ∧ u' = stepMerged lv m u p a

def MergedSteps (lv : LevelData) (m : MergedData) :
    (Nat → Nat) → Nat → List Nat → (Nat → Nat) → Nat → Prop
  | u, p, [], u', p' => u' = u ∧ p' = p
  | u, p, a :: as, u', p' =>
      MergedStep lv m u p a (stepMerged lv m u p a) ∧
      MergedSteps lv m (stepMerged lv m u p a) (p ^^^ 1) as u' p'

theorem apply_checked_mergedStep {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) {s u : Nat → Nat} {p i : Nat}
    {s' u' : Nat → Nat} {p' : Nat} {win bwin : Bool}
    (hs : StateRep lv m s u) (hi : i < lv.N) (hp : p = 0 ∨ p = 1)
    (happly : apply lv s p i = (s', p', true, win))
    (hmerged : applyMerged lv m u p (m.repAt i) = (u', p', true, bwin)) :
    MergedStep lv m u p (m.repAt i) u' ∧
    StateRep lv m s' u' := by
  have hsim := apply_sim hv hs hi hp
  dsimp only at hsim
  rw [happly, hmerged] at hsim
  have hrep : StateRep lv m s' u' := hsim.2.2.1
  have hstep : MergedStep lv m u p (m.repAt i) u' := by
    unfold applyMerged at hmerged
    by_cases hzero : u (m.repAt i) = 0
    · rw [if_pos hzero] at hmerged
      simp at hmerged
    · rw [if_neg hzero] at hmerged
      have hu' : stepMerged lv m u p (m.repAt i) = u' := by
        have := congrArg (fun q : (Nat → Nat) × Nat × Bool × Bool => q.1) hmerged
        simpa using this
      exact ⟨hzero, hu'.symm⟩
  exact ⟨hstep, hrep⟩

theorem out_irrefl {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) {p c : Nat} (hp : p = 0 ∨ p = 1) (hc : c < m.M) :
    c ∉ m.out p c := by
  have hEff := hv.effFacts p hp c hc
  dsimp only at hEff
  have hcNot := hEff.2.1
  have hMem := hEff.2.2.1
  intro hout
  exact hcNot ((hMem c).mpr hout)

theorem stepMerged_small {lv : LevelData} {m : MergedData}
    {u : Nat → Nat} {p a c : Nat} (hp : p = 0 ∨ p = 1) (hc : c < m.M)
    (hsmall : u c ≤ 2) :
    stepMerged lv m u p a c ≤ 2 := by
  rw [stepMerged_value hc]
  by_cases hmem : c ∈ m.out p a
  · simp only [hmem, if_true]
    exact Nat.min_le_left 2 _
  · simp only [hmem, if_false]
    by_cases hca : c = a
    · subst c
      simp
      omega
    · simp only [hca, if_false]
      exact hsmall
