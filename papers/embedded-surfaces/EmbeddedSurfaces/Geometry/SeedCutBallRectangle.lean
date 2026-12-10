import EmbeddedSurfaces.Geometry.SeedCutBallMarked
import EmbeddedSurfaces.Geometry.SeedCutBallBanks

/-! A common rectangular parameter for both copies of every disk. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.CutBall

private def diamondHeight : C(Bank,ℝ) := ⟨fun x => 1-|x.val|,by fun_prop⟩
private def circleHeight : C(Bank,ℝ) := ⟨fun x => Real.sqrt (1-x.val^2),by fun_prop⟩
private theorem diamondPos (x : Bank) : 0≤diamondHeight x := sub_nonneg.mpr (abs_le.mpr x.property)
private theorem circleSq (x : Bank) : (circleHeight x)^2=1-x.val^2 := by
  apply Real.sq_sqrt
  have h := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (abs_le.mpr x.property)
  rw [sq_abs,one_pow] at h; linarith

private theorem sameZeros (x : Bank) : diamondHeight x=0 ↔ circleHeight x=0 := by
  change 1-|x.val|=0 ↔ _; rw [sub_eq_zero,eq_comm]
  have h := circleSq x
  have p : 0≤circleHeight x := Real.sqrt_nonneg _
  constructor
  · intro e; have v := congrArg (fun x : ℝ => x^2) e
    rw [sq_abs,one_pow] at v; nlinarith
  · intro e; apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp; rw [sq_abs,one_pow]; rw [e] at h; linarith

private def diskFromColumns : thickening circleHeight ≃ₜ closedDisk where
  toFun p := ⟨(p.val.1.val,p.val.2),by
    change p.val.1.val^2+p.val.2^2≤1
    have h := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr p.property
    change |p.val.2|^2≤(circleHeight p.val.1)^2 at h
    rw [sq_abs,circleSq] at h; linarith⟩
  invFun p := by
    have h := p.property; change p.val.1^2+p.val.2^2≤1 at h
    have hx : |p.val.1|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; linarith [sq_nonneg p.val.2])
    refine ⟨(⟨p.val.1,abs_le.mp hx⟩,p.val.2),Real.le_sqrt_of_sq_le ?_⟩
    rw [sq_abs]; linarith
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.prodMk _ (by fun_prop)
    apply Continuous.subtype_mk; fun_prop

private theorem diamond_norm (a b : ℝ) : max |a+b| |a-b|=|a|+|b| := by
  simp only [abs,max_def]; split_ifs <;> linarith

abbrev Rectangle := Bank × unitInterval

private def diamondToRectangle : thickening diamondHeight ≃ₜ Rectangle where
  toFun p := by
    let a := p.val.1.val; let b := p.val.2
    have h : |a|+|b|≤1 := by have hp := p.property; change |b|≤1-|a| at hp; linarith
    have hs := max_le_iff.mp ((diamond_norm a b).trans_le h)
    exact (⟨a+b,abs_le.mp hs.1⟩,⟨(a-b+1)/2,by obtain ⟨u,v⟩ := abs_le.mp hs.2; constructor <;> linarith⟩)
  invFun p := by
    let s := p.1.val; let t := 2*p.2.val-1
    let a := (s+t)/2; let b := (s-t)/2
    have e : a+b=s := by dsimp [a,b]; ring
    have f : a-b=t := by dsimp [a,b]; ring
    have hs : |s|≤1 := abs_le.mpr p.1.property
    have ht : |t|≤1 := abs_le.mpr (by dsimp [t]; constructor <;> linarith [p.2.property.1,p.2.property.2])
    have h : |a|+|b|≤1 := by rw [←diamond_norm,e,f]; exact max_le hs ht
    refine ⟨(⟨a,abs_le.mp (show |a|≤1 by linarith [abs_nonneg b])⟩,b),?_⟩
    change |b|≤1-|a|; linarith
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; dsimp; ring
    · dsimp; ring
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext; dsimp; ring
    · apply Subtype.ext; dsimp; ring
  continuous_toFun := by apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.prodMk _ (by fun_prop)
    apply Continuous.subtype_mk; fun_prop

/-- One rectangular coordinate system, shared literally by all marked faces. -/
def rectangleDisk : Rectangle ≃ₜ closedDisk :=
  (diamondToRectangle.symm.trans (HeightBall.changeHeight diamondHeight circleHeight diamondPos
    (fun _ => Real.sqrt_nonneg _) sameZeros)).trans diskFromColumns

private def unitize : Bank ≃ₜ unitInterval where
  toFun x := ⟨(x.val+1)/2,by constructor <;> linarith [x.property.1,x.property.2]⟩
  invFun t := ⟨2*t.val-1,by constructor <;> linarith [t.property.1,t.property.2]⟩
  left_inv x := by apply Subtype.ext; dsimp; ring
  right_inv x := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

/-- A disk-to-unit-square parametrization directly usable for product marks. -/
def productParameter : closedDisk ≃ₜ unitInterval × unitInterval :=
  rectangleDisk.symm.trans (unitize.prodCongr (Homeomorph.refl _))

def rectangleOnBall {g : ℕ} (i : Fin g) (b : Bool) : C(Rectangle,HeightBall.Cube) :=
  (diskOnBall i b).comp (⟨rectangleDisk,rectangleDisk.continuous⟩ : C(Rectangle,closedDisk))

theorem rectangle_embedding {g : ℕ} (i : Fin g) (b : Bool) : IsClosedEmbedding (rectangleOnBall i b) :=
  (diskOnBall_embedding i b).comp rectangleDisk.isClosedEmbedding

theorem rectangle_pairing {g : ℕ} (i : Fin g) (s : Bank) (t : unitInterval) :
    glue g (rectangleOnBall i true (s,t))=glue g (rectangleOnBall i false (s,t)) := by
  apply Subtype.ext
  exact (glue_disk i true _).trans (glue_disk i false _).symm

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.rectangleDisk
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.rectangle_pairing
