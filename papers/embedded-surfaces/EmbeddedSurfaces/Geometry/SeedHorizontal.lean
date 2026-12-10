import EmbeddedSurfaces.Geometry.SeedPageBoundary
import EmbeddedSurfaces.Geometry.SeedPageTransport
import EmbeddedSurfaces.Geometry.SeedSurfaceFactorCalibration

/-! Based horizontal restriction theorem on the two actual boundary pages of
the polynomial model after all preliminary disk replacements. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1200000
attribute [local irreducible] EmbeddedSurfaces.Geometry.Seed.ProductMarking.actual
set_option backward.isDefEq.respectTransparency true
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.Horizontal
open Rim RimIncidence ProductMarking PageBoundary PageTransport LongitudeSubgroups
variable {g : ℕ}
private abbrev top (x : Page g) : ((actual g).symm (x,1)).val ∈ surface g := endpoint g x 1 (Or.inr rfl)
private abbrev bottom (x : Page g) : ((actual g).symm (x,0)).val ∈ surface g := endpoint g x 0 (Or.inl rfl)
abbrev upper (g : ℕ) : C(Page g,surface g) := boundaryPage (actual g) 1 top
abbrev lower (g : ℕ) : C(Page g,surface g) := boundaryPage (actual g) 0 bottom
def lambda (g : ℕ) : Path (upper g (south g)) (lower g (south g)) :=
  down (actual g) top bottom (south g) (south_mem g)
theorem pages_embedded (g : ℕ) : IsEmbedding (upper g) ∧ IsEmbedding (lower g) :=
  ⟨page_embedding (actual g) 1 top,page_embedding (actual g) 0 bottom⟩

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i))
local notation "O" => DiskAccess.outside p L (SectionTracks.widths arcs s)

def base : O := by
  letI := DiskAccess.outside_connected p L (d:=SectionTracks.widths arcs s) (fun i => (s i).hd)
  exact Classical.choice (inferInstance : Nonempty O)

variable (q : DiskAccess.outside p L (SectionTracks.widths arcs s))
theorem south_clear (i : Fin g) : south g ∉ range (PageProjection.arc i) := by
  rintro ⟨u,he⟩
  have e := Quotient.exact (s:=pairing g) (a:=port i false u) he
  rcases e with h|⟨j,b,t,_,h⟩
  · have h' := congrArg (fun v : HeightBall.Square => v.val.2) h
    change (1:ℝ) = -1 at h'; linarith
  · have h' := congrArg (fun v : HeightBall.Square => v.val.2) h
    change (-1:ℝ) = 1 at h'; linarith

private theorem starting_clean : upper g (south g) ∈ BoundaryDual.clean g := by
  intro i hn
  have eqn : PageProjection.project (BoundaryDual.inclusion (upper g (south g))) = south g :=
    congrArg Prod.fst ((actual g).apply_symm_apply (south g,(1:unitInterval)))
  exact south_clear i (eqn ▸ (PageProjection.disk_iff _ i).mp hn)

def cleanApproach : Path
    (⟨q.val,DiskAccess.outside_clean p L (fun i => (s i).hd) q.property⟩ : BoundaryDual.clean g)
    ⟨upper g (south g),starting_clean⟩ := by
  letI := BoundaryDual.boundary_connected g
  exact PathConnectedSpace.somePath _ _

def approach : Path q.val (upper g (south g)) :=
  (cleanApproach p L arcs s q).map continuous_subtype_val

local notation "a₀" => Path.Homotopic.Quotient.mk (approach p L arcs s q)
local notation "D" => DiskItinerary.toCut p L (SectionTracks.widths arcs s) (fun i => (s i).hd) q

def pageBasis : Loops (Page g) (south g) ≃* FreeGroup (Fin g) :=
  PageWords.basis (actual g) (south g) D (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk (approach p L arcs s q)) BoundaryDual.inclusion)

def fromUpper : Loops (Page g) (south g) →* Loops (surface g) q.val :=
  mapBasedLoops (x:=south g) (u:=q.val) (upper g) a₀
def fromLower : Loops (Page g) (south g) →* Loops (surface g) q.val :=
  mapBasedLoops (x:=south g) (u:=q.val) (lower g) (a₀ ▷ Path.Homotopic.Quotient.mk (lambda g))

variable (T : ∀ i, FramedTube (s i))
local notation "B" => pageBasis p L arcs s q
local notation "h₊" => fromUpper p L arcs s q
local notation "h₋" => fromLower p L arcs s q

/-- For corresponding classes in the upper and lower pages the full
geometric section reads the same word in the same based knot inclusions. -/
theorem both_words (w : Loops (Page g) (south g)) :
    let ρ := DiskPush.based p L arcs s T q
    let W := FreeGroup.lift fun i => DiskWhiskers.knotMap p L arcs s i 1 (s i).d ((T i).constantLongitude 1)
    ρ (h₊ w) = W (B w) ∧ ρ (h₋ w) = W (B w) :=
  both_images (actual g) top bottom (south g) (south_mem g) p L arcs s T q a₀ w

variable (χ : ∀ i, Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
  (positive : ∀ i, χ i (meridian (FramedTube.endCircle (s i)) 1) = .ofAdd 1)
  (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4)) (hg : 0 < g)
  (infinite : ∀ i, orderOf (localLongitude arcs s T χ i) = 0)

local notation "rho" => DiskPush.based p L arcs s (normalized arcs s T χ) q
local notation "U₀" => longitudeSubgroup p L arcs s T χ
local notation "ell" => longitude p L arcs s T χ
local notation "W₀" => FreeGroup.lift ell

include positive o v hg infinite in
/-- The two actual pages map isomorphically to one and the same subgroup
of the actual preliminary exterior, under the based normalized collar
push. Positive meridional characters, infinite order of the local longitudes,
and homological orientations for the marked presentation are explicit inputs. -/
theorem horizontal_restrictions :
    ∃ J : Loops (Page g) (south g) ≃* U₀,
      (∀ w, rho (h₊ w) = (J w).val ∧ rho (h₋ w) = (J w).val) ∧
      (∀ i, let y := (B).symm (FreeGroup.of i)
            rho (h₊ y) = ell i ∧ rho (h₋ y) = ell i) ∧
      Function.Injective h₊ ∧ Function.Injective h₋ := by
  let iw := words_injective p L arcs s T χ positive o v hg infinite
  have ran : (W₀).range = U₀ := FreeGroup.range_lift_eq_closure
  let J : Loops (Page g) (south g) ≃* U₀ := (B).trans ((MonoidHom.ofInjective iw).trans (MulEquiv.subgroupCongr ran))
  have eqn (w) : rho (h₊ w) = (J w).val ∧ rho (h₋ w) = (J w).val :=
    both_words p L arcs s q (normalized arcs s T χ) w
  refine ⟨J,eqn,?_,?_,?_⟩
  · intro i
    have h := both_words p L arcs s q (normalized arcs s T χ) ((B).symm (FreeGroup.of i))
    change _ = W₀ (B ((B).symm (FreeGroup.of i))) ∧ _ = W₀ (B ((B).symm (FreeGroup.of i))) at h
    rwa [(B).apply_symm_apply,FreeGroup.lift_apply_of] at h
  · intro k l e
    exact J.injective (Subtype.ext ((eqn k).1.symm.trans ((congrArg rho e).trans (eqn l).1)))
  · intro k l e
    exact J.injective (Subtype.ext ((eqn k).2.symm.trans ((congrArg rho e).trans (eqn l).2)))

end EmbeddedSurfaces.Geometry.Seed.Horizontal
#print axioms EmbeddedSurfaces.Geometry.Seed.Horizontal.both_words
#print axioms EmbeddedSurfaces.Geometry.Seed.Horizontal.horizontal_restrictions
