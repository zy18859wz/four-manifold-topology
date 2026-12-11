import SurfaceConcordance.GraphBuildSurface

/-! The annular attachment and the double, as topological quotients.
The interval of the thickening is rescaled from [-1,1] to [0,1].
Folding and then retracting onto the twisted bundle gives a direct way
to evaluate the band classes in the fundamental group of the double. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Topology Set
open Klein (Ann V Mobius torus band rim)
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000

abbrev Q := Surface × I
def topAnn : C(Ann,Q) := ⟨fun z => (annular z,1),annular.continuous.prodMk continuous_const⟩
def sideAnn : C(Ann,V) := torus.comp parallels

def attach : Seam Ann Q V where
  left := topAnn
  right := sideAnn
  injL := fun _ _ h => annular_closed.injective (congrArg (fun z : Q => z.1) h)
  injR := fun _ _ h => parallels_inj (Klein.torus_closed.injective h)

abbrev M := attach.Space

def minus : Set M := attach.L '' (univ ×ˢ ({0} : Set I))
def plus : Set M :=
  (attach.L '' ((interior (range annular))ᶜ ×ˢ ({1} : Set I))) ∪
  (attach.R '' (torus '' (interior (range parallels))ᶜ))

def edge : Set M := minus ∪ plus
theorem edge_closed : IsClosed edge := by
  apply IsClosed.union
  · exact attach.closed_left _ (isClosed_univ.prod isClosed_singleton)
  · exact (attach.closed_left _ (isOpen_interior.isClosed_compl.prod isClosed_singleton)).union
      (attach.closed_right _ (Klein.torus_closed.isClosedMap _ isOpen_interior.isClosed_compl))

instance edge_compact : CompactSpace ↥edge := isCompact_iff_compactSpace.mp edge_closed.isCompact

def pole : Ann := (Concat.mid,0)
instance edge_nonempty : Nonempty ↥edge :=
  ⟨⟨attach.L (annular pole,0), .inl ⟨(annular pole,0),⟨mem_univ _,rfl⟩,rfl⟩⟩⟩

def duplicate : Seam ↥edge M M where
  left := ⟨Subtype.val,continuous_subtype_val⟩
  right := ⟨Subtype.val,continuous_subtype_val⟩
  injL := Subtype.val_injective
  injR := Subtype.val_injective
abbrev N := duplicate.Space

instance M_hausdorff : T2Space M := attach.hausdorff
local instance segment_path : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
instance Surface_path : PathConnectedSpace Surface := doubleTile.path
instance Q_path : PathConnectedSpace Q := inferInstanceAs (PathConnectedSpace (Surface × I))
instance M_path : PathConnectedSpace M := attach.path
instance N_hausdorff : T2Space N := duplicate.hausdorff
instance N_path : PathConnectedSpace N := duplicate.path

theorem double_topology : CompactSpace N ∧ T2Space N ∧ PathConnectedSpace N :=
  ⟨inferInstance,inferInstance,inferInstance⟩

def fold : C(N,M) := duplicate.descend (ContinuousMap.id _) (ContinuousMap.id _) (fun _ => rfl)
theorem fold_first (p : M) : fold (duplicate.L p) = p := rfl
theorem fold_second (p : M) : fold (duplicate.R p) = p := rfl

def includeV : C(V,N) := duplicate.L.comp attach.R
def includeQ : C(Q,N) := duplicate.L.comp attach.L
def includedBand (n : ℤ) : C(Mobius,N) := includeV.comp (band n)

theorem embed_V : IsClosedEmbedding includeV :=
  includeV.continuous.isClosedEmbedding (duplicate.inj_left.comp attach.inj_right)
theorem embed_Q : IsClosedEmbedding includeQ :=
  includeQ.continuous.isClosedEmbedding (duplicate.inj_left.comp attach.inj_left)
theorem embed_band (n : ℤ) : IsClosedEmbedding (includedBand n) :=
  embed_V.comp (Klein.band_closed n)

theorem seam_eq (z : Ann) : includeQ (topAnn z) = includeV (sideAnn z) :=
  congrArg duplicate.L (attach.joined z)

theorem identified_rim (n : ℤ) (u : Cycle) :
    includedBand n (rim u) = includeQ (annular (Concat.mid,u),1) := by
  change includeV (band n (rim u)) = includeQ (topAnn (Concat.mid,u))
  rw [seam_eq,Klein.common_boundary]
  change includeV (torus (0,u)) = includeV (torus (longitude Concat.mid,u))
  rw [longitude_zero]

theorem band_in_Q_iff (n : ℤ) (z : Mobius) :
    includedBand n z ∈ range includeQ ↔ z ∈ range rim := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨a,_,ha⟩ := (attach.cross p (band n z)).mp (duplicate.inj_left h)
    exact (Klein.band_meets_torus n z).mp ⟨parallels a,ha⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,(identified_rim n u).symm⟩

def fromQ : C(Q,V) :=
  torus.comp ⟨fun p => (ang (transverse p.1),longitudinal p.1),
    ((ang.continuous.comp transverse.continuous).comp continuous_fst).prodMk
      (longitudinal.continuous.comp continuous_fst)⟩

theorem fromQ_seam (z : Ann) : fromQ (topAnn z) = sideAnn z := by
  change torus (ang (transverse (annular z)),longitudinal (annular z)) =
    torus (ang (offset z.1),z.2)
  rw [transverse_annular,longitudinal_annular]

def toV : C(M,V) := attach.descend fromQ (ContinuousMap.id _) fromQ_seam
def retractV : C(N,V) := toV.comp fold
theorem retract_inc (v : V) : retractV (includeV v) = v := rfl
theorem retract_Q (q : Q) : retractV (includeQ q) = fromQ q := rfl

def baseN : N := includeV Klein.base
def baseQ : Q := topAnn pole

theorem basepoint : includeQ baseQ = baseN := by
  rw [baseQ,seam_eq]
  change includeV (torus (longitude Concat.mid,0)) =
    includeV (torus (((0:ℝ):Cycle),((0/2:ℝ):Cycle)))
  rw [longitude_zero,zero_div,AddCircle.coe_zero]

def detector : FundamentalGroup N baseN →* DihedralGroup 0 :=
  Klein.detect.comp (FundamentalGroup.map retractV baseN)

def coreN (n : ℤ) : FundamentalGroup N baseN :=
  FundamentalGroup.map includeV Klein.base (Klein.core n)
def boundaryN : FundamentalGroup N baseN :=
  FundamentalGroup.map includeV Klein.base Klein.boundary

theorem detector_core (n : ℤ) : detector (coreN n) = .sr (-n:ℤ) := Klein.detect_core n
theorem coreN_squared (n : ℤ) : coreN n ^ 2 = boundaryN := by
  exact (map_pow (FundamentalGroup.map includeV Klein.base) (Klein.core n) 2).symm.trans
    (congrArg (FundamentalGroup.map includeV Klein.base) (Klein.core_squared n))
theorem detector_boundary : detector boundaryN = 1 := Klein.detect_boundary

theorem retract_loop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (g : C(Y,X)) (h : g.comp f = ContinuousMap.id X) (x : X) :
    Function.Injective (FundamentalGroup.map f x) := by
  have a : Function.Injective (FundamentalGroup.map (g.comp f) x) := by
    rw [h]
    intro u v e
    apply CategoryTheory.End.ext
    have q := congrArg (fun p => p.asHom) e
    change Path.Homotopic.Quotient.map u.asHom (ContinuousMap.id X) =
      Path.Homotopic.Quotient.map v.asHom (ContinuousMap.id X) at q
    have idem (p : Path.Homotopic.Quotient x x) :
        p.map (ContinuousMap.id X) = p := by
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      rfl
    rwa [idem,idem] at q
  have maps (p : FundamentalGroup X x) : FundamentalGroup.map (g.comp f) x p =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x p) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp
  intro u v e
  apply a
  rw [maps,maps,e]

theorem bundle_pi_injective : Function.Injective (FundamentalGroup.map includeV Klein.base) :=
  retract_loop includeV retractV rfl _
theorem first_pi_injective (x : M) :
    Function.Injective (FundamentalGroup.map duplicate.L x) :=
  retract_loop duplicate.L fold rfl _

theorem distinct_coreN : Function.Injective coreN :=
  bundle_pi_injective.comp Klein.distinct

theorem boundaryN_infinite (n : ℤ) (h : boundaryN ^ n = 1) : n = 0 := by
  apply Klein.boundary_infinite n
  apply bundle_pi_injective
  exact (map_zpow (FundamentalGroup.map includeV Klein.base) Klein.boundary n).trans
    (h.trans (map_one (FundamentalGroup.map includeV Klein.base)).symm)
end SurfaceConcordance.GraphBuild



