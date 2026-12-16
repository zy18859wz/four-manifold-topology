module

public import Brunnian.Germs.Reference

/-!
# The normal determinant and surface orientation in the tube

Use the first two coordinates for the oriented normal plane. On the
unit sphere in the last three coordinates the outward unit normal is
the point itself. The signed area of two tangent vectors is the
determinant obtained by prepending that outward normal.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Real KnotUnits Stereo Filter Topology
open scoped ContDiff

def area (p u v : V) : ℝ :=
  p 2 * (u 3 * v 4 - u 4 * v 3) - p 3 * (u 2 * v 4 - u 4 * v 2) +
    p 4 * (u 2 * v 3 - u 3 * v 2)

def n₁ : Space := ((1,0),0)
def n₂ : Space := ((0,1),0)
def t₁ : Space := (0,(1,0))
def t₂ : Space := (0,(0,1))

def normalDet (f : Space → V) : ℝ :=
  fderiv ℝ f 0 n₁ 0 * fderiv ℝ f 0 n₂ 1 -
    fderiv ℝ f 0 n₂ 0 * fderiv ℝ f 0 n₁ 1

def surfaceDet (f : Space → V) : ℝ :=
  area (f 0) (fderiv ℝ f 0 t₁) (fderiv ℝ f 0 t₂)

theorem area_tilt (a : ℝ) (x u v : V) : area (tilt a x) (tilt a u) (tilt a v) = area x u v := by
  have h (w : V) : tilt a w 2 = cos a * w 2 - sin a * w 3 := rfl
  have k (w : V) : tilt a w 3 = sin a * w 2 + cos a * w 3 := rfl
  have l (w : V) : tilt a w 4 = w 4 := rfl
  simp only [area,h,k,l]
  linear_combination (x 2 * (u 3 * v 4 - u 4 * v 3) - x 3 * (u 2 * v 4 - u 4 * v 2) +
    x 4 * (u 2 * v 3 - u 3 * v 2)) * cos_sq_add_sin_sq a

theorem area_sweep (a : ℝ) (x u v : V) :
    area (sweep a x) (sweep a u) (sweep a v) = area x u v := by
  have h (w : V) : sweep a w 2 = w 2 := rfl
  have k (w : V) : sweep a w 3 = cos a * w 3 - sin a * w 4 := rfl
  have l (w : V) : sweep a w 4 = sin a * w 3 + cos a * w 4 := rfl
  simp only [area,h,k,l]
  linear_combination (x 2 * (u 3 * v 4 - u 4 * v 3) - x 3 * (u 2 * v 4 - u 4 * v 2) +
    x 4 * (u 2 * v 3 - u 3 * v 2)) * cos_sq_add_sin_sq a

def tiltL (a : ℝ) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := tilt a
      map_add' := by
        intro x y
        funext j
        simp only [tilt,Pi.add_apply,pt]
        split_ifs <;> ring
      map_smul' := by
        intro r x
        funext j
        simp only [tilt,Pi.smul_apply,pt,smul_eq_mul,RingHom.id_apply]
        split_ifs <;> ring }

def sweepL (b : ℝ) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := sweep b
      map_add' := by
        intro x y
        funext j
        simp only [sweep,Pi.add_apply,pt]
        split_ifs <;> ring
      map_smul' := by
        intro r x
        funext j
        simp only [sweep,Pi.smul_apply,pt,smul_eq_mul,RingHom.id_apply]
        split_ifs <;> ring }

def undo (a b : ℝ) : V →L[ℝ] V := (tiltL (-a)).comp (sweepL (-b))

theorem undo_apply (a b : ℝ) (x : V) :
    undo a b x = tilt (-a) (sweep (-b) x) := rfl

theorem undo_turn (a b : ℝ) {x : V} (hx : x ∈ cap) : undo a b (turn a b x) = x := by
  rw [undo_apply,turn,comp_apply,sweep_inv b (tilt_maps a hx),tilt_inv a hx]

theorem turn_undo (a b : ℝ) {x : V} (hx : x ∈ cap) : turn a b (undo a b x) = x := by
  obtain ⟨y,hy,rfl⟩ := (turn_diff a b).onto hx
  rw [undo_turn a b hy]

theorem undo_maps (a b : ℝ) : MapsTo (undo a b) cap cap :=
  (tilt_maps (-a)).comp (sweep_maps (-b))

theorem undo_determinants {f : Space → V} (d : DifferentiableAt ℝ f 0) (a b : ℝ) :
    normalDet (undo a b ∘ f) = normalDet f ∧
    surfaceDet (undo a b ∘ f) = surfaceDet f := by
  have eq := ((undo a b).hasFDerivAt.comp _ d.hasFDerivAt).fderiv
  simp only [normalDet,surfaceDet,eq,comp_apply,ContinuousLinearMap.comp_apply]
  refine ⟨rfl,?_⟩
  rw [undo_apply,undo_apply,undo_apply,area_tilt,area_sweep]

/-- The two signs of a ball, read directly from its coordinates in
the given product tube. The surface determinant uses the chosen
orientation of the core via the tube parametrization. -/
def Signs (s : ℝ) (f : Space → V) : Prop :=
  0 < normalDet f ∧ 0 < s * surfaceDet f

/-- Actual smooth coordinates of a cutting chart near its center. -/
def InTube {X : Four} (K : Tubed X) (b : V → V) (f : Space → V) : Prop :=
  ∃ U : Set Space, IsOpen U ∧ (0 : Space) ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
    ∀ x ∈ U, f x ∈ cap ∧ K.tube (f x) = b (write x)

def DirectBall {X : Four} (s : ℝ) (K : Tubed X) (b : V → V) : Prop :=
  CutsDisk K b ∧ ∃ f, InTube K b f ∧ Signs s f

theorem InTube.unique {X : Four} {K : Tubed X} {b : V → V} {f g : Space → V}
    (p : InTube K b f) (q : InTube K b g) : f =ᶠ[𝓝 0] g := by
  obtain ⟨U,o,z,_,h⟩ := p
  obtain ⟨T,w,t,_,k⟩ := q
  filter_upwards [o.eventually_mem z,w.eventually_mem t] with x hx ht
  exact K.emb.inj (h x hx).1 (k x ht).1 ((h x hx).2.trans (k x ht).2.symm)

theorem InTube.signs {X : Four} {K : Tubed X} {b : V → V} {f g : Space → V}
    (p : InTube K b f) (q : InTube K b g) (s : ℝ) : Signs s f ↔ Signs s g := by
  have k := p.unique q
  rw [Signs,Signs,normalDet,normalDet,surfaceDet,surfaceDet,k.eq_of_nhds,k.fderiv_eq]

end Brunnian.Germs
