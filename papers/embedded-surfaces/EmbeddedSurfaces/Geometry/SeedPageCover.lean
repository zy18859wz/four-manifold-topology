import EmbeddedSurfaces.Geometry.SeedPageWall
import EmbeddedSurfaces.Topology.BasedNaturality

/-! A two-open cover of the actual polynomial boundary. The two vertex
spaces retract onto the corresponding pages. Each geometric overlap is a
boundary component times an open interval. -/
noncomputable section
open Set Topology Function unitInterval OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open ProductMarking PageBoundary HeightBall
variable {g : ℕ}
private def endTime (b : Bool) : unitInterval := if b then 1 else 0
private def allowed (b : Bool) (t : ℝ) : Prop := if b then 1/3<t else t<2/3

def band (g : ℕ) (b : Bool) : Set (wall g) := {p | allowed b p.val.2.val}
private theorem band_open (g : ℕ) (b : Bool) : IsOpen (band g b) := by
  cases b
  · exact isOpen_lt (by fun_prop : Continuous fun p : wall g => p.val.2.val) continuous_const
  · exact isOpen_lt continuous_const (by fun_prop : Continuous fun p : wall g => p.val.2.val)

def retract (g : ℕ) (b : Bool) : C(band g b,Page g) :=
  ⟨fun p => p.val.val.1,by fun_prop⟩

def side (g : ℕ) (b : Bool) : C(Page g,band g b) where
  toFun p := ⟨⟨(p,endTime b),by cases b <;> first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr rfl)⟩,by
    cases b <;> norm_num [band,allowed,endTime]⟩
  continuous_toFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

private def slide (a s t : unitInterval) : unitInterval :=
  ⟨(1-a.val)*s.val+a.val*t.val,by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr a.property.2) s.property.1) (mul_nonneg a.property.1 t.property.1)
    · nlinarith only [mul_nonneg (sub_nonneg.mpr a.property.2) (sub_nonneg.mpr s.property.2),
        mul_nonneg a.property.1 (sub_nonneg.mpr t.property.2)]⟩
private theorem slide_cont : Continuous (fun p : unitInterval × unitInterval × unitInterval =>
    slide p.1 p.2.1 p.2.2) := by apply Continuous.subtype_mk; change Continuous (fun p : unitInterval × unitInterval × unitInterval =>
      (1-p.1.val)*p.2.1.val+p.1.val*p.2.2.val); fun_prop

private theorem moveWall (b : Bool) (a : unitInterval) (u : band g b) :
    (u.val.val.1,slide a (endTime b) u.val.val.2) ∈ wall g := by
  rcases u.val.property with ht|per
  · rcases ht with h|h
    · cases b
      · left; left; apply Subtype.ext; change (1-a.val)*0+a.val*u.val.val.2.val=0; rw [h]; simp
      · have hh : 1/3 < u.val.val.2.val := u.property; rw [h] at hh; norm_num at hh
    · cases b
      · have hh : u.val.val.2.val<2/3 := u.property; rw [h] at hh; norm_num at hh
      · left; right; apply Subtype.ext; change (1-a.val)*1+a.val*u.val.val.2.val=1; rw [h]; simp
  · exact Or.inr per

private theorem moveBand (b : Bool) (a : unitInterval) (u : band g b) :
    allowed b (slide a (endTime b) u.val.val.2).val := by
  cases b
  · have h : u.val.val.2.val < 2/3 := u.property
    change (1-a.val)*0+a.val*u.val.val.2.val < 2/3
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr a.property.2) u.val.val.2.property.1]
  · have h : 1/3 < u.val.val.2.val := u.property
    change 1/3 < (1-a.val)*1+a.val*u.val.val.2.val
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr a.property.2) (sub_nonneg.mpr u.val.val.2.property.2)]

/-- The vertical contraction leaves the page coordinate fixed at all times. -/
def contraction (g : ℕ) (b : Bool) : ((side g b).comp (retract g b)).Homotopy (.id _) where
    toFun := fun p => ⟨⟨(p.2.val.val.1,slide p.1 (endTime b) p.2.val.val.2),moveWall b p.1 p.2⟩,moveBand b p.1 p.2⟩
    continuous_toFun := by
      apply Continuous.subtype_mk; apply Continuous.subtype_mk; apply Continuous.prodMk (by fun_prop)
      exact slide_cont.comp (show Continuous (fun p : unitInterval × band g b => (p.1,endTime b,p.2.val.val.2)) by fun_prop)
    map_zero_left := fun u => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (by
      change (1-0)*(endTime b).val+0*u.val.val.2.val=(endTime b).val; ring))))
    map_one_left := fun u => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (by
      change (1-1)*(endTime b).val+1*u.val.val.2.val=u.val.val.2.val; ring))))

/-- Collapse a page band onto its horizontal end through its own points. -/
def pages (g : ℕ) (b : Bool) : ContinuousMap.HomotopyEquiv (Page g) (band g b) where
  toFun := side g b
  invFun := retract g b
  left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  right_inv := ⟨contraction g b⟩

private instance pageConnected (g : ℕ) : PathConnectedSpace (Page g) := by
  letI : PathConnectedSpace Square := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0:Plane) 1).isPathConnected (Metric.nonempty_closedBall.mpr zero_le_one))
  infer_instance

private theorem band_conn (g : ℕ) (b : Bool) : PathConnectedSpace (band g b) := by
  let H := pages g b
  have h (x : band g b) : Joined (H (H.invFun x)) x :=
    ⟨(H.right_inv.some.evalAt x)⟩
  exact { nonempty := ⟨H (PageBoundary.south g)⟩
          joined := fun x y => (h x).symm.trans (((PathConnectedSpace.joined (H.invFun x) (H.invFun y)).map H.continuous).trans (h y)) }

abbrev Middle := ↥(Ioo (1/3:ℝ) (2/3))
private def time (s : Middle) : unitInterval := ⟨s.val,by constructor <;> linarith [s.property.1,s.property.2]⟩
def seam (g : ℕ) (V : Set (Page g)) : Set (wall g) :=
  {p | p.val.1 ∈ V ∧ p.val.2.val ∈ Ioo (1/3:ℝ) (2/3)}

/-- Normal product coordinates on the overlap, retaining its geometric peripheral coordinate. -/
def seamEquiv (g : ℕ) (V : Set (Page g)) : seam g V ≃ₜ ↥(perimeter g ∩ V) × Middle where
  toFun p := (⟨p.val.val.1,(p.val.property.resolve_left (fun h => by
    rcases h with ht|ht <;> have k := p.property.2 <;> rw [ht] at k <;> norm_num at k)),p.property.1⟩,
    ⟨p.val.val.2.val,p.property.2⟩)
  invFun p := ⟨⟨(p.1.val,time p.2),Or.inr p.1.property.1⟩,p.1.property.2,p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    apply Continuous.prodMk (by fun_prop); apply Continuous.subtype_mk; fun_prop

/-- The open boundary regions restrict on the glued perimeter to its nonempty
path-connected components. This takes no group or attaching-map data. -/
structure Regions (g : ℕ) (κ : Type*) where
  patch : κ → Set (Page g)
  isOpen : ∀ j, IsOpen (patch j)
  connected : ∀ j, IsPathConnected (perimeter g ∩ patch j)
  point : ∀ j, ↥(perimeter g ∩ patch j)
  covers : ∀ x ∈ perimeter g, ∃ j, x ∈ patch j
  disjoint : ∀ {i j}, i ≠ j → Disjoint (perimeter g ∩ patch i) (perimeter g ∩ patch j)
  preferred : κ

private theorem seam_open (g : ℕ) {V : Set (Page g)} (h : IsOpen V) : IsOpen (seam g V) :=
  (h.preimage (by fun_prop : Continuous fun p : wall g => p.val.1)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : wall g => p.val.2.val))

variable {κ : Type*} (D : Regions g κ)
private theorem seam_conn (j : κ) : PathConnectedSpace (seam g (D.patch j)) := by
  letI : PathConnectedSpace (↥(perimeter g ∩ D.patch j)) := isPathConnected_iff_pathConnectedSpace.mp (D.connected j)
  letI : PathConnectedSpace Middle := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (1/3:ℝ) (2/3)).isPathConnected (Set.nonempty_Ioo.mpr (by norm_num)))
  exact (seamEquiv g _).symm.pathConnectedSpace

private def middlePoint (j : κ) : seam g (D.patch j) :=
  (seamEquiv g _).symm (D.point j,⟨1/2,by constructor <;> norm_num⟩)

def rootPath (j : κ) : Path (south g) (D.point j).val := by
  classical
  exact if h : south g=(D.point j).val then (Path.refl (south g)).cast rfl h.symm else PathConnectedSpace.somePath _ _

private def arm (b : Bool) (u : band g b) (a : Path (south g) ((retract g b) u)) :
    Arrow (side g b (south g)) u :=
  (.mk (a.map (side g b).continuous)) ▷ (.mk ((contraction g b).evalAt u))

private theorem arm_project (b : Bool) (u : band g b) (a : Path (south g) ((retract g b) u)) :
    (arm b u a).map (retract g b) = .mk a := by
  rw [arm,map_trans]
  erw [←Path.Homotopic.Quotient.mk_map,←Path.Homotopic.Quotient.mk_map]
  have one : (a.map (side g b).continuous).map (retract g b).continuous = a := by ext t; rfl
  have two : ((contraction g b).evalAt u).map (retract g b).continuous = Path.refl ((retract g b) u) := by ext t; rfl
  erw [one,two,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl]
  rfl

/-- Actual two-open van Kampen cover with one edge per supplied component
of the geometric page perimeter. -/
def cover : StarCover Unit κ (wall g) where
  U := band g true
  V _ := band g false
  E _ j := seam g (D.patch j)
  center := side g true (south g)
  sideBasepoint _ := side g false (south g)
  overlapBasepoint _ := middlePoint D
  overlap_subset_left _ _ _ h := h.2.1
  overlap_subset_right _ _ _ h := h.2.2
  common := by
    intro x i ha hb
    have hp := x.property.resolve_left (fun h => by
      rcases h with e|e
      · change 1/3 < x.val.2.val at ha; rw [e] at ha; norm_num at ha
      · change x.val.2.val < 2/3 at hb; rw [e] at hb; norm_num at hb)
    obtain ⟨j,hj⟩ := D.covers _ hp
    exact ⟨j,hj,ha,hb⟩
  cover x := by
    by_cases h : 1/3 < x.val.2.val
    · exact Or.inl h
    · exact Or.inr ⟨(),by change x.val.2.val<2/3; linarith⟩
  disjoint_sides := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  disjoint_overlaps _ := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hp := x.property.resolve_left (fun h => by
      rcases h with e|e <;> have ht := hi.2 <;> rw [e] at ht <;> norm_num at ht)
    exact Set.disjoint_left.mp (D.disjoint hij) ⟨hp,hi.1⟩ ⟨hp,hj.1⟩
  openU := band_open g true
  openV _ := band_open g false
  openE _ j := seam_open g (D.isOpen j)
  connU := band_conn g true
  connV _ := band_conn g false
  connE _ := seam_conn D
  preferred := D.preferred
  leftPath _ j := arm true _ (rootPath D j)
  rightPath _ j := arm false _ (rootPath D j)

open RimIncidence
/-- Both vertex groups are the based group of the same physical page. -/
def vertex (b : Bool) := loopEquiv (pages g b).symm (side g b (south g))

/-- A loop in the geometric overlap projected into the physical perimeter
and then included in the page, based along the chosen access path. -/
def peripheral (j : κ) : (cover D).OverlapGroup () j →* Loops (Page g) (south g) :=
  mapBasedLoops (⟨fun x => x.val.val.1,by fun_prop⟩ : C(seam g (D.patch j),Page g)) (.mk (rootPath D j))

/-- Both boundary maps are the same geometric perimeter homomorphism in the
two copies of the page. This records the orientation of the common loop. -/
theorem attaching_maps (j : κ) (x : (cover D).OverlapGroup () j) :
    vertex (g:=g) true ((cover D).left () j x) = peripheral D j x ∧
    vertex (g:=g) false ((cover D).right () j x) = peripheral D j x := by
  let P := cover D
  have formula (b : Bool) (inc : C(P.E () j,band g b))
      (a : Path (south g) ((retract g b) (inc (P.overlapBasepoint () j)))) :
      vertex (g:=g) b (mapBasedLoops inc (arm b _ a) x) =
        mapBasedLoops ((retract g b).comp inc) (.mk a) x := by
    change onLoops (retract g b) _ _ = _
    rw [←Based.based_refl,Based.compose,arm_project,Path.Homotopic.Quotient.refl_trans]
    rfl
  exact ⟨formula true (P.leftInclusion () j) (rootPath D j),
    formula false (P.rightInclusion () j) (rootPath D j)⟩

theorem attaching (j : κ) (x : (cover D).OverlapGroup () j) :
    vertex (g:=g) true ((cover D).left () j x) = vertex (g:=g) false ((cover D).right () j x) :=
  (attaching_maps D j x).1.trans (attaching_maps D j x).2.symm

/-- Presentation of the actual surface group in terms of the two page bands,
the common edge inclusions and the based stable letters. -/
def groupEquiv : Loops (surface g) ((surfaceEquiv g).symm (cover D).basepoint) ≃*
    Loops (wall g) (cover D).basepoint :=
  Based.equivalence (surfaceEquiv g)
    (.mk ((Path.refl (cover D).basepoint).cast rfl ((surfaceEquiv g).apply_symm_apply _)))

theorem presentation {G : Type*} [Group G]
    (f : (cover D).CenterGroup →* G) (h : (cover D).SideGroup () →* G) (l : κ → G)
    (fixed : l D.preferred=1)
    (edges : ∀ j p, f ((cover D).left () j p) = MulAut.conj (l j) (h ((cover D).right () j p))) :
    ∃! Φ : Loops (surface g) ((surfaceEquiv g).symm (cover D).basepoint) →* G,
      let F := Φ.comp (groupEquiv D).symm.toMonoidHom
      F.comp (cover D).fromU=f ∧ F.comp ((cover D).fromV ())=h ∧
      ∀ j, F ((cover D).stableLetter () j)=l j := by
  let P := cover D
  let e := groupEquiv D
  have comp : P.Compatible f (fun _ => h) (fun _ j => l j) :=
    ⟨fun _ => fixed, fun _ => edges⟩
  obtain ⟨F,HF,uniq⟩ := P.mapping comp
  have cancel (T : Loops _ P.basepoint →* G) : (T.comp e.toMonoidHom).comp e.symm.toMonoidHom=T := by
    ext z; exact congrArg T (e.apply_symm_apply z)
  refine ⟨F.comp e.toMonoidHom,?_,?_⟩
  · dsimp only; rw [show groupEquiv D=e from rfl,cancel]; exact ⟨HF.1,HF.2.1 (),HF.2.2 ()⟩
  · intro T hh
    change (T.comp e.symm.toMonoidHom).comp P.fromU=f ∧ _ at hh
    have ee : T.comp e.symm.toMonoidHom=F := uniq _ ⟨hh.1,fun _ => hh.2.1, fun _ => hh.2.2⟩
    ext z
    exact (congrArg T (e.symm_apply_apply z)).symm.trans (DFunLike.congr_fun ee (e z))

/-- A specific representative for a bridge in the wall, including both
horizontal access paths and both vertical half-intervals. -/
private def bridgeArm (j : κ) (b : Bool) :
    Path (side g b (south g)).val (middlePoint D j).val := by
  let u : band g b := ⟨(middlePoint D j).val,by
    cases b
    · exact (cover D).overlap_subset_right () j (middlePoint D j).property
    · exact (cover D).overlap_subset_left () j (middlePoint D j).property⟩
  exact (((rootPath D j).map (side g b).continuous).trans
    ((contraction g b).evalAt u)).map continuous_subtype_val

def bridgeRep (j : κ) : Path (cover D).basepoint ((cover D).sidePoint ()) :=
  (bridgeArm D j true).trans (bridgeArm D j false).symm

theorem bridgeRep_class (j : κ) : Path.Homotopic.Quotient.mk (bridgeRep D j)=(cover D).connectingPath () j := rfl

private theorem entire_trans {X : Type*} [TopologicalSpace X] (Q : X → Prop)
    {x y z : X} (p : Path x y) (q : Path y z) (hp : ∀ t, Q (p t)) (hq : ∀ t, Q (q t)) (t) :
    Q (p.trans q t) := by rw [Path.trans_apply]; split <;> first | apply hp | apply hq

private theorem arm_south (j : κ) (h : (D.point j).val=south g) (b : Bool) (t : unitInterval) :
    ((bridgeArm D j b t).val).1=south g := by
  have hr (s : unitInterval) : rootPath D j s=south g := by
    unfold rootPath; rw [dif_pos h.symm]; rfl
  exact entire_trans (fun y : band g b => y.val.val.1=south g) _ _
    (fun s => hr s) (fun _ => h) t

theorem bridgeRep_south (j : κ) (h : (D.point j).val=south g) (t : unitInterval) :
    (bridgeRep D j t).val.1=south g := by
  exact entire_trans (fun y : wall g => y.val.1=south g) (bridgeArm D j true) (bridgeArm D j false).symm
    (arm_south D j h true) (fun _ => arm_south D j h false _) t

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.pages
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.seamEquiv
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.attaching
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.presentation
