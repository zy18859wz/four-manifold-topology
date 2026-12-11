import SurfaceConcordance.GraphBuildCyclic

/-! A parallel annulus in the first tile and the doubled interval fibres above it.
The vertical coordinate on the entire double collapses the V-piece to the half-period. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def second (t : I) : ℝ := 5/32 + (t:ℝ)/16
theorem second_bounds (t : I) : second t ∈ Icc (5/32:ℝ) (7/32) := by
  unfold second
  constructor <;> linarith [t.property.1,t.property.2]

def parallelTile : C(Ann,Tile) :=
  ⟨fun z => ⟨(ang (second z.1),z.2), .inl ⟨⟨second z.1,by
    constructor <;> linarith [(second_bounds z.1).1,(second_bounds z.1).2],rfl⟩,mem_univ _⟩⟩,
    (Continuous.prodMk (ang.continuous.comp (by unfold second; fun_prop))
      continuous_snd).subtype_mk _⟩

def B : C(Ann,Surface) := doubleTile.L.comp parallelTile

theorem second_Ico (t : I) : second t ∈ Ico (-1/2:ℝ) (-1/2+1) := by
  constructor <;> linarith [(second_bounds t).1,(second_bounds t).2]

theorem B_closed : IsClosedEmbedding B := by
  apply B.continuous.isClosedEmbedding
  intro x y e
  have h : parallelTile x = parallelTile y := doubleTile.inj_left e
  have t := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) (second_Ico x.1)
    (second_Ico y.1)).mp (congrArg (fun z : Tile => z.1.1) h)
  unfold second at t
  exact Prod.ext (Subtype.ext (by linarith)) (congrArg (fun z : Tile => z.1.2) h)

theorem away (x : Ann) : B x ∉ range annular := by
  rintro ⟨y,e⟩
  have h : parallelTile x = annularTile y := doubleTile.inj_left e.symm
  have o : offset y.1 ∈ Ico (-1/2:ℝ) (-1/2+1) := by
    constructor <;> linarith [(offset_bounds y.1).1,(offset_bounds y.1).2]
  have t := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) (second_Ico x.1) o).mp
    (congrArg (fun z : Tile => z.1.1) h)
  linarith [(second_bounds x.1).1,(offset_bounds y.1).2]

def angleM : C(M,Cycle) := attach.descend
  ⟨fun q => ang ((q.2:ℝ)/2),ang.continuous.comp (by fun_prop)⟩
  (ContinuousMap.const _ Band.half) (fun _ => rfl)

theorem angle_edge (x : ↥edge) : angleM x.val = - angleM x.val := by
  rcases x with ⟨m,h⟩
  rcases h with ⟨⟨s,t⟩,⟨_,ht⟩,rfl⟩|⟨⟨s,t⟩,⟨_,ht⟩,rfl⟩|⟨v,_,rfl⟩
  · have h : t = 0 := ht
    subst t
    change ((0/2:ℝ):Cycle) = -((0/2:ℝ):Cycle)
    simp
  · have h : t = 1 := ht
    subst t
    exact eq_neg_iff_add_eq_zero.mpr Band.half_add_half
  · exact eq_neg_iff_add_eq_zero.mpr Band.half_add_half

def vertical : C(N,Cycle) :=
  duplicate.descend angleM ⟨fun m => -angleM m,angleM.continuous.neg⟩ angle_edge

def clip (r : ℝ) : I := projIcc 0 1 zero_le_one r
theorem clip_cont : Continuous clip := continuous_projIcc (h:=zero_le_one)
theorem clip_eq {r : ℝ} (h : r ∈ Icc (0:ℝ) 1) : (clip r:ℝ) = r := by
  rw [clip,projIcc_of_mem _ h]

def left (s : Surface) (t : I) := includeQ (s,t)
def right (s : Surface) (t : I) := duplicate.R (attach.L (s,t))

theorem agree_low (s : Surface) : left s 0 = right s 0 :=
  duplicate.joined ⟨attach.L (s,0),.inl ⟨(s,0),⟨mem_univ _,rfl⟩,rfl⟩⟩

theorem agree_high (a : Ann) : left (B a) 1 = right (B a) 1 :=
  duplicate.joined ⟨attach.L (B a,1),.inr (.inl ⟨(B a,1),
    ⟨fun h => away a (interior_subset h),rfl⟩,rfl⟩)⟩

def climb (a : Ann) (r : ℝ) : N :=
  if r ≤ 1/2 then left (B a) (clip (2*r))
  else if r ≤ 1 then right (B a) (clip (2-2*r)) else left (B a) (clip (2*r-2))

theorem climb_cont : Continuous (fun z : Ann × ℝ => climb z.1 z.2) := by
  have l (f : Ann × ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun z => left (B z.1) (clip (f z))) :=
    includeQ.continuous.comp ((B.continuous.comp continuous_fst).prodMk (clip_cont.comp hf))
  have r : Continuous (fun z : Ann × ℝ => right (B z.1) (clip (2-2*z.2))) :=
    duplicate.R.continuous.comp (attach.L.continuous.comp
      ((B.continuous.comp continuous_fst).prodMk (clip_cont.comp (by fun_prop))))
  unfold climb
  apply Continuous.if_le (l _ (by fun_prop)) _ continuous_snd continuous_const
  · rintro ⟨a,t⟩ (ht : t = 1/2)
    subst t
    norm_num [clip,projIcc]
    exact agree_high a
  · apply Continuous.if_le r (l _ (by fun_prop)) continuous_snd continuous_const
    rintro ⟨a,t⟩ (ht : t = 1)
    subst t
    norm_num [clip,projIcc]
    exact (agree_low _).symm

theorem read_climb (a : Ann) {r : ℝ} (hr : r ∈ Icc (0:ℝ) (3/2)) :
    vertical (climb a r) = ang r := by
  unfold climb
  split_ifs with h k
  · change ang ((clip (2*r):ℝ)/2) = ang r
    rw [clip_eq (by constructor <;> linarith [hr.1,hr.2]),show 2*r/2 = r by ring]
  · change -(((clip (2-2*r):ℝ)/2:ℝ):Cycle) = (r:Cycle)
    rw [clip_eq (by constructor <;> linarith [hr.1,hr.2]),← AddCircle.coe_neg,
      show -((2-2*r)/2) = (↑(-1:ℤ):ℝ)+r by push_cast; ring,Klein.int_shift]
  · change (((clip (2*r-2):ℝ)/2:ℝ):Cycle) = (r:Cycle)
    rw [clip_eq (by constructor <;> linarith [hr.1,hr.2]),
      show (2*r-2)/2 = (↑(-1:ℤ):ℝ)+r by push_cast; ring,Klein.int_shift]

theorem fold_climb (a : Ann) (r : ℝ) : ∃ t, fold (climb a r) = attach.L (B a,t) := by
  unfold climb
  split_ifs <;> exact ⟨_,rfl⟩

end SurfaceConcordance.GraphBuild.Cyclic

