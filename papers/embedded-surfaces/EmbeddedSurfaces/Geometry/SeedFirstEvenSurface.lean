import EmbeddedSurfaces.Geometry.SeedFirstEvenCut

/-! Nonseparation on the closed surface of the actual two-chord first
circle. The two cut pages join through the vertical fiber at the southern
basepoint, which is distinct from both chosen chord endpoints. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
namespace EmbeddedSurfaces.Geometry.Seed.FirstEvenSurface
open ProductMarking HeightBall FirstChords FirstEvenLines PolygonTransport EvenFirstCircuit EvenSimpleCircuit PageBoundary
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level
variable {g : ℕ}

def coords (y : surface g) : Page g×unitInterval := (surfaceEquiv g y).val
private theorem up (q : Page g) : coords (Horizontal.upper g q)=(q,1) := (actual g).apply_symm_apply _
private theorem dn (q : Page g) : coords (Horizontal.lower g q)=(q,0) := (actual g).apply_symm_apply _
private theorem fib (a t : unitInterval) : coords ((height g).evalAt a t)=(southMap g a,unitInterval.symm t) := (actual g).apply_symm_apply _
private theorem inj : Injective (@coords g) := Subtype.val_injective.comp (surfaceEquiv g).injective

theorem image (a b : unitInterval) (i j : Fin g) : range (curve a b i j)=range (freeLoop a b i j) := by
  apply le_antisymm
  · rintro y ⟨z,rfl⟩
    let h:=RimIncidence.angleEquiv.symm z
    let q:=AddCircle.equivIco (1:ℝ) 0 h
    let t : unitInterval:=⟨q.val,q.2.1,by simpa [q] using q.2.2.le⟩
    have e : (t.val : AddCircle (1:ℝ))=h := AddCircle.coe_equivIco (p:=(1:ℝ)) (a:=0) (y:=h)
    exact ⟨t,(FourEdgeCircle.turn_at (freeLoop a b i j) t).symm.trans (congrArg (FourEdgeCircle.turn _) e)⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨Rim.Cutoff.turn t,curve_parameter ..⟩

theorem on_curve (a b : unitInterval) (i j : Fin g) (y : surface g) :
    y∈range (curve a b i j) ↔
      ((coords y).2=1 ∧ (coords y).1∈range (arc a b i false)) ∨ (coords y).1=southMap g b ∨
      (coords y).1=southMap g a ∨ ((coords y).2=0 ∧ (coords y).1∈range (arc b a j true)) := by
  rw [image]
  simp only [freeLoop,upperArm,lowerArm,Path.trans_range,Path.symm_range,mem_union]
  constructor
  · rintro ((⟨t,rfl⟩|⟨t,rfl⟩)|(⟨t,rfl⟩|⟨t,rfl⟩))
    · apply Or.inl; refine ⟨?_,?_⟩
      · exact congrArg Prod.snd (up (arc a b i false t))
      · exact ⟨t,(congrArg Prod.fst (up (arc a b i false t))).symm⟩
    · rw [fib]; exact Or.inr (Or.inl rfl)
    · rw [fib]; exact Or.inr (Or.inr (Or.inl rfl))
    · right; right; right
      let q:=arc b a j true (unitInterval.symm t)
      exact ⟨congrArg Prod.snd (dn q),unitInterval.symm t,(congrArg Prod.fst (dn q)).symm⟩
  · rintro (⟨hv,⟨t,ht⟩⟩|hb|ha|⟨hv,⟨t,ht⟩⟩)
    · left; left; refine ⟨t,inj ?_⟩
      change coords (Horizontal.upper g _)=_; rw [up]
      exact Prod.ext ht hv.symm
    · left; right; refine ⟨unitInterval.symm (coords y).2,inj ?_⟩
      rw [fib,unitInterval.symm_symm]; exact Prod.ext hb.symm rfl
    · right; left; refine ⟨unitInterval.symm (coords y).2,inj ?_⟩
      rw [fib,unitInterval.symm_symm]; exact Prod.ext ha.symm rfl
    · right; right; refine ⟨unitInterval.symm t,inj ?_⟩
      change coords (Horizontal.lower g (arc b a j true (unitInterval.symm (unitInterval.symm t))))=_
      rw [dn,unitInterval.symm_symm]; exact Prod.ext ht hv.symm

private theorem south_inj : Injective (southMap g) := by
  intro a b e
  rcases Quotient.exact e with he|⟨i,c,v,he,_⟩
  · exact Subtype.ext (congrArg (fun q : Square => q.val.1) he)
  · exact ((by norm_num : (-1:ℝ)≠1) (congrArg (fun q : Square => q.val.2) he)).elim

private theorem perimeter_arc {a b : unitInterval} (ha : a<1) (hb : b<1) (i : Fin g) (v : Bool) (q : Page g)
    (hq : q∈perimeter g) (e : q ∈ range (arc a b i v)) : q=southMap g a ∨ q=southMap g b := by
  obtain ⟨t,rfl⟩:=e
  have z:= (arc_boundary ha hb i v t).mp (fun s => (wall_iff _).mp (Or.inr hq))
  rcases z with rfl|rfl
  · exact Or.inl (Path.source _)
  · exact Or.inr (Path.target _)

private def vertical {q : Page g} (h : q∈perimeter g) : C(unitInterval,surface g) :=
  ((surfaceEquiv g).symm : C(wall g,surface g)).comp
    ⟨fun t => ⟨(q,t),Or.inr h⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩
private theorem vertical_coords {q : Page g} (h : q∈perimeter g) (t) : coords (vertical h t)=(q,t) :=
  congrArg Subtype.val ((surfaceEquiv g).apply_symm_apply _)

theorem nonseparating (r : ℕ) (hr : 0<r) {a b : unitInterval} (ha : 0<a) (hab : a<b) (hb : b<1) :
    IsPathConnected (range (curve a b (i₀ r hr) (i₁ r hr)))ᶜ := by
  let n:=2*r
  let i:=i₀ r hr; let j:=i₁ r hr
  let A:=arc a b i false; let B:=arc b a j true
  let Z:=(range (curve a b i j))ᶜ
  obtain ⟨pcA,pcB⟩:=cuts r hr hab
  have upOK (q : Page n) (hq : q∉range A) : Horizontal.upper n q∈Z := by
    intro bad
    have h:=(on_curve _ _ _ _ _).mp bad
    rw [up] at h
    rcases h with h|h|h|h
    · exact hq h.2
    · exact hq ⟨1,A.target.trans h.symm⟩
    · exact hq ⟨0,A.source.trans h.symm⟩
    · exact one_ne_zero h.1
  have dnOK (q : Page n) (hq : q∉range B) : Horizontal.lower n q∈Z := by
    intro bad
    have h:=(on_curve _ _ _ _ _).mp bad
    rw [dn] at h
    rcases h with h|h|h|h
    · exact zero_ne_one h.1
    · exact hq ⟨0,B.source.trans h.symm⟩
    · exact hq ⟨1,B.target.trans h.symm⟩
    · exact hq h.2
  have vis (q : Page n) (hp : q∈perimeter n) (h₁ : q≠southMap n a) (h₂ : q≠southMap n b) :
      q∉range A ∧ q∉range B := by
    exact ⟨fun h => (perimeter_arc (hab.trans hb) hb i false q hp h).elim h₁ h₂,
      fun h => (perimeter_arc hb (hab.trans hb) j true q hp h).elim h₂ h₁⟩
  have vert {q : Page n} (hp : q∈perimeter n) (h₁ : q≠southMap n a) (h₂ : q≠southMap n b) (s t : unitInterval) :
      JoinedIn Z (vertical hp s) (vertical hp t) := by
    refine ⟨((along s).symm.trans (along t)).map (vertical hp).continuous,?_⟩
    intro u bad
    have h:=(on_curve a b i j (vertical hp (((along s).symm.trans (along t)) u))).mp bad
    rw [vertical_coords] at h
    rcases h with h|h|h|h
    · exact (vis q hp h₁ h₂).1 h.2
    · exact h₂ h
    · exact h₁ h
    · exact (vis q hp h₁ h₂).2 h.2
  let q₀:=southMap n 0
  have per : q₀∈perimeter n := by
    have h:=(wall_iff (q₀,half)).mpr (south_boundary 0 half)
    exact h.resolve_left (by rintro (e|e) <;> norm_num [half,Subtype.ext_iff] at e)
  have m₁ : q₀≠southMap n a := fun e => ha.ne (south_inj e)
  have m₂ : q₀≠southMap n b := fun e => (ha.trans hab).ne (south_inj e)
  have m:=vis q₀ per m₁ m₂
  have upper {q : Page n} (hq : q∉range A) : JoinedIn Z (Horizontal.upper n q₀) (Horizontal.upper n q) :=
    ((pcA.joinedIn _ m.1 _ hq).map (Horizontal.upper n).continuous.continuousOn).mono (by rintro _ ⟨y,hy,rfl⟩; exact upOK y hy)
  have lower {q : Page n} (hq : q∉range B) : JoinedIn Z (Horizontal.upper n q₀) (Horizontal.lower n q) := by
    have vu : vertical per 1=Horizontal.upper n q₀ := inj ((vertical_coords per 1).trans (up _).symm)
    have vd : vertical per 0=Horizontal.lower n q₀ := inj ((vertical_coords per 0).trans (dn _).symm)
    have access:=vert per m₁ m₂ 1 0
    rw [vu,vd] at access
    exact access.trans (((pcB.joinedIn _ m.2 _ hq).map (Horizontal.lower n).continuous.continuousOn).mono
      (by rintro _ ⟨y,hy,rfl⟩; exact dnOK y hy))
  refine ⟨Horizontal.upper n q₀,upOK _ m.1,?_⟩
  intro y hy
  have no := fun h => hy ((on_curve a b i j y).mpr h)
  rcases (surfaceEquiv n y).property with (ht|ht)|hp
  · have eqn : Horizontal.lower n (coords y).1=y := inj ((dn _).trans (Prod.ext rfl ht.symm))
    exact eqn ▸ lower (fun h => no (Or.inr (Or.inr (Or.inr ⟨ht,h⟩))))
  · have eqn : Horizontal.upper n (coords y).1=y := inj ((up _).trans (Prod.ext rfl ht.symm))
    exact eqn ▸ upper (fun h => no (Or.inl ⟨ht,h⟩))
  · have x : (coords y).1≠southMap n a := fun h => no (Or.inr (Or.inr (Or.inl h)))
    have z : (coords y).1≠southMap n b := fun h => no (Or.inr (Or.inl h))
    have us : vertical hp 1=Horizontal.upper n (coords y).1 := inj ((vertical_coords hp _).trans (up _).symm)
    have finish : vertical hp (coords y).2=y := inj (vertical_coords hp _)
    have way:=vert hp x z 1 (coords y).2
    rw [us,finish] at way
    exact (upper (vis _ hp x z).1).trans way
end EmbeddedSurfaces.Geometry.Seed.FirstEvenSurface
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstEvenSurface.on_curve
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstEvenSurface.nonseparating
