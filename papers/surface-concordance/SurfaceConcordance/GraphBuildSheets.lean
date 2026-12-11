import SurfaceConcordance.GraphBuildRest

/-! A single sequence of embedded annuli joining the cut horizontal levels
in the actual double. Their union with the retained pieces is path connected
and has a lift over the fold that agrees with the chosen section on Q. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def horizontal (d i : ℕ) : C(Surface,N) :=
  ⟨fun s => left s (clip (2*level d i)),includeQ.continuous.comp
    (continuous_id.prodMk continuous_const)⟩

def bridge (d i : ℕ) : C(Ann,N) :=
  ⟨fun a => climb a (realLift d i a.1),climb_cont.comp (continuous_id.prodMk
    ((realLift_smooth d i).continuous.comp (continuous_subtype_val.comp continuous_fst)))⟩

theorem bridge_range {d i} (hi : i < d) (y : ℝ) : realLift d i y ∈ Icc (0:ℝ) (3/2) := by
  have n : next d i ∈ Icc (0:ℝ) (3/2) := by
    unfold next
    split
    · constructor <;> linarith [level_pos d (i+1),level_lt (show i+1 < d by assumption)]
    · constructor <;> linarith [level_pos d 0,level_lt (show 0 < d by omega)]
  obtain ⟨a,b⟩ := beta_range y
  have l : level d i ∈ Icc (0:ℝ) (3/2) :=
    ⟨(level_pos _ _).le,by linarith [level_lt hi]⟩
  exact convex_Icc (0:ℝ) (3/2) l n (sub_nonneg.mpr b) a (by ring)

theorem bridge_read {d i} (hi : i < d) (a : Ann) :
    vertical (bridge d i a) = value d i a.1 := read_climb a (bridge_range hi _)

theorem same_base {d i j} {a b : Ann} (h : bridge d i a = bridge d j b) : a = b := by
  obtain ⟨s,hs⟩ := fold_climb a (realLift d i a.1)
  obtain ⟨t,ht⟩ := fold_climb b (realLift d j b.1)
  have e := attach.inj_left (hs.symm.trans ((congrArg fold h).trans ht))
  exact B_closed.injective (congrArg (fun z : Q => z.1) e)

theorem bridge_closed (d i) : IsClosedEmbedding (bridge d i) :=
  (bridge d i).continuous.isClosedEmbedding (fun _ _ h => same_base h)

theorem bridges_disjoint (d) :
    Pairwise (fun i j : Fin d => Disjoint (range (bridge d i)) (range (bridge d j))) := by
  intro i j ne
  rw [disjoint_left]
  rintro z ⟨a,rfl⟩ ⟨b,e⟩
  have r := same_base e
  subst b
  have h := congrArg vertical e.symm
  rw [bridge_read i.isLt,bridge_read j.isLt] at h
  exact ne (value_injective d a.1 h)

theorem start {d i} (hi : i < d) (u : Cycle) :
    bridge d i (0,u) = horizontal d i (B (0,u)) := by
  change climb _ (realLift d i 0) = _
  have h : realLift d i 0 = level d i := by
    simp [realLift,beta_low (show (0:ℝ) ≤ 1/3 by norm_num)]
  rw [h,climb,ite_eq_left (level_lt hi).le]
  rfl

theorem finish {d i} (hi : i+1 < d) (u : Cycle) :
    bridge d i (1,u) = horizontal d (i+1) (B (1,u)) := by
  change climb _ (realLift d i 1) = _
  have h : realLift d i 1 = level d (i+1) := by
    simp [realLift,beta_high (show (1:ℝ) ∈ Icc (2/3:ℝ) 1 by norm_num),next,hi]
  rw [h,climb,ite_eq_left (level_lt hi).le]
  rfl

theorem finish_last {d i} (hi : i+1 = d) (u : Cycle) :
    bridge d i (1,u) = horizontal d 0 (B (1,u)) := by
  change climb _ (realLift d i 1) = _
  have h : realLift d i 1 = level d 0+1 := by
    simp [realLift,beta_high (show (1:ℝ) ∈ Icc (2/3:ℝ) 1 by norm_num),next,hi]
  have p := level_pos d 0
  rw [h,climb,ite_eq_right (by linarith : ¬level d 0+1 ≤ 1/2),
    ite_eq_right (by linarith : ¬level d 0+1 ≤ 1),show 2*(level d 0+1)-2 = 2*level d 0 by ring]
  rfl

def patch (d i : ℕ) : Set N := horizontal d i '' rest ∪ range (bridge d i)
def chain (d : ℕ) : ℕ → Set N
  | 0 => patch d 0
  | n+1 => chain d n ∪ patch d (n+1)

theorem patch_connected {d i} (hi : i < d) : IsPathConnected (patch d i) := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  exact (rest_connected.image (horizontal d i).continuous).union
    (isPathConnected_range (bridge d i).continuous)
    ⟨_,⟨_,lower_rest 0,(start hi 0).symm⟩,⟨_,rfl⟩⟩

theorem last_in (d i) : patch d i ⊆ chain d i := by
  cases i with
  | zero => exact Subset.rfl
  | succ n => exact subset_union_right

theorem chain_connected {d i} (hi : i < d) : IsPathConnected (chain d i) := by
  induction i with
  | zero => exact patch_connected hi
  | succ n ih =>
    exact (ih (by omega)).union (patch_connected hi)
      ⟨_,last_in d n (.inr ⟨(1,0),rfl⟩),.inl ⟨_,upper_rest 0,(finish hi 0).symm⟩⟩

def sheets (d : ℕ) := chain d (d-1)
theorem sheets_connected {d} (hd : 0 < d) : IsPathConnected (sheets d) :=
  chain_connected (by omega)

theorem patch_fold {d i x} (hx : x ∈ patch d i) : fold x ∈ range attach.L := by
  rcases hx with ⟨s,_,rfl⟩|⟨a,rfl⟩
  · exact ⟨(s,clip (2*level d i)),rfl⟩
  · obtain ⟨t,ht⟩ := fold_climb a (realLift d i a.1)
    exact ⟨_,ht.symm⟩

theorem chain_fold {d i x} (hx : x ∈ chain d i) : fold x ∈ range attach.L := by
  induction i with
  | zero => exact patch_fold hx
  | succ i ih => exact Or.elim hx ih patch_fold

theorem last_annular (d : ℕ) (z : Ann) : horizontal d (d-1) (annular z) ∈ sheets d :=
  last_in d (d-1) (.inl ⟨_,annular_rest z,rfl⟩)

def folded (d : ℕ) : C(↥(sheets d),Q) :=
  let e := (attach.L.continuous.isClosedEmbedding attach.inj_left).isEmbedding.toHomeomorph
  ⟨fun x => e.symm ⟨fold x.val,chain_fold (d:=d) (i:=d-1) x.property⟩,
    e.symm.continuous.comp ((fold.continuous.comp continuous_subtype_val).subtype_mk _)⟩

theorem folded_eq (d) (z : ↥(sheets d)) : attach.L (folded d z) = fold z.val := by
  let e := (attach.L.continuous.isClosedEmbedding attach.inj_left).isEmbedding.toHomeomorph
  exact congrArg Subtype.val (e.apply_symm_apply
    ⟨fold z.val,chain_fold (d:=d) (i:=d-1) z.property⟩)

def liftSheets (d : ℕ) : C(↥(sheets d),LiftN) :=
  ⟨fun z => ⟨(z.val,(sectionQ (folded d z)).val.2),by
    change toV (fold z.val) = _
    rw [← folded_eq d z]
    rfl⟩,
   (continuous_subtype_val.prodMk
     (continuous_subtype_val.comp (sectionQ.continuous.comp (folded d).continuous)).snd).subtype_mk _⟩

theorem sheets_projection (d) (z : ↥(sheets d)) : projection (liftSheets d z) = z.val := rfl

theorem lifted_last_annular (d) (z : Ann) :
    liftSheets d ⟨_,last_annular d z⟩ =
      sectionQ (annular z,clip (2*level d (d-1))) := by
  let p : ↥(sheets d) := ⟨_,last_annular d z⟩
  have h : folded d p = (annular z,clip (2*level d (d-1))) := attach.inj_left (folded_eq d p)
  exact Subtype.ext (Prod.ext rfl (congrArg (fun q : Q => (sectionQ q).val.2) h))


theorem in_chain {d i : ℕ} {x : N} : x ∈ chain d i ↔ ∃ j ≤ i, x ∈ patch d j := by
  induction i with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,mem_union,ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨n+1,le_rfl,h⟩
    · rintro ⟨j,hj,h⟩
      rcases hj.eq_or_lt with e|k
      · subst j
        exact .inr h
      · exact .inl ⟨j,by omega,h⟩

def times (d : ℕ) (i : Fin d) : I := clip (2*level d i)

theorem time_eq {d} (i : Fin d) : (times d i:ℝ) = 2*level d i :=
  clip_eq (by constructor <;> linarith [level_pos d i,level_lt i.isLt])

theorem times_mono (d) : StrictMono (times d) := by
  intro i j h
  change (times d i:ℝ) < (times d j:ℝ)
  rw [time_eq,time_eq]
  linarith [level_mono d (show i.val < j.val from h)]

theorem time_interior {d} (i : Fin d) : times d i ∈ Ioo (0:I) 1 := by
  change 0 < (times d i:ℝ) ∧ (times d i:ℝ) < 1
  rw [time_eq]
  constructor <;> linarith [level_pos d i,level_lt i.isLt]

theorem exact_column {d : ℕ} (hd : 0 < d) (s : Surface) (hs : s ∈ rest)
    (hb : s ∉ range B) (z : N) (h : z ∈ sheets d) (t : I)
    (ht : fold z = attach.L (s,t)) : ∃ i : Fin d, z = includeQ (s,t) ∧ t = times d i := by
  obtain ⟨j,hj,hu⟩ := in_chain.mp (show z ∈ chain d (d-1) from h)
  rcases hu with ⟨y,_,rfl⟩|⟨a,rfl⟩
  · have e : (y,clip (2*level d j)) = (s,t) := attach.inj_left ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨⟨j,by omega⟩,rfl,rfl⟩
  · obtain ⟨u,hu⟩ := fold_climb a (realLift d j a.1)
    exact (hb ⟨a,congrArg (fun z : Q => z.1) (attach.inj_left (hu.symm.trans ht))⟩).elim

theorem horizontal_mem {d : ℕ} (s : Surface) (hs : s ∈ rest) (i : Fin d) :
    includeQ (s,times d i) ∈ sheets d :=
  in_chain.mpr ⟨i,by omega,.inl ⟨s,hs,rfl⟩⟩

def columnEquiv {d : ℕ} (hd : 0 < d) (s : Surface) (hs : s ∈ rest)
    (hb : s ∉ range B) : Fin d ≃ {z : ↥(sheets d) // (folded d z).1 = s} := by
  have place (i : Fin d) : folded d ⟨_,horizontal_mem s hs i⟩ = (s,times d i) :=
    attach.inj_left (folded_eq d _)
  let f : Fin d → {z : ↥(sheets d) // (folded d z).1 = s} :=
    fun i => ⟨⟨_,horizontal_mem s hs i⟩, congrArg (fun z : Q => z.1) (place i)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j e
    have he : includeQ (s,times d i) = includeQ (s,times d j) :=
      congrArg (fun z => z.val.val) e
    exact (times_mono d).injective (congrArg (fun z : Q => z.2) (embed_Q.injective he))
  · rintro ⟨z,hz⟩
    have h : fold z.val = attach.L (s,(folded d z).2) := by
      rw [← folded_eq d z,← hz]
    obtain ⟨i,e,hi⟩ := exact_column hd s hs hb _ z.property _ h
    rw [hi] at e
    exact ⟨i,Subtype.ext (Subtype.ext e.symm)⟩

theorem annular_away (z : Ann) : annular z ∉ range B := by
  rintro ⟨a,ha⟩
  exact away a ⟨z,ha.symm⟩

theorem upper_extension {d : ℕ} (hd : 0 < d) (z : Ann) (t : I)
    (above : clip (2*level d (d-1)) ≤ t) :
    includeQ (annular z,t) ∈ sheets d ↔ t = clip (2*level d (d-1)) := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := exact_column hd _ (annular_rest z) (annular_away z) _ h t rfl
    let k : Fin d := ⟨d-1,by omega⟩
    have hi : i ≤ k := Fin.le_def.mpr (by dsimp [k]; omega)
    apply le_antisymm _ above
    rw [e]
    change times d i ≤ times d k
    exact (times_mono d).monotone hi
  · rintro rfl
    exact last_annular d z

theorem lifted_top (j : ℤ) (u : Cycle) :
    sectionQ (annular (Concat.mid,u),1) = annulusAbove j (0,u) :=
  (annulus_boundary j u).symm

end SurfaceConcordance.GraphBuild.Cyclic



