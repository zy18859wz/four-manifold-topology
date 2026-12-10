import EmbeddedSurfaces.Geometry.SeedCircuitIndex
/-! Explicit geometric identification of the full page perimeter as a disjoint
union of one or two circles. Coordinates are linear on every free disk gap. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.BoundaryCircles
open ProductMarking PerimeterArcs ArcFibers CircuitIndex
abbrev Clock := AddCircle (1:ℝ)
def phase (g : ℕ) (i : Index g) (s : unitInterval) : ℝ :=
  ((rank g i:ℝ) + s.val)/(length g (color g i):ℝ)
def position (g : ℕ) : C(Index g × unitInterval, Color g × Clock) where
  toFun x := (color g x.1,(phase g x.1 x.2 : Clock))
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    have c : Continuous (fun t : unitInterval => (phase g i t : Clock)) := by
      apply (AddCircle.continuous_mk' (1:ℝ)).comp
      unfold phase; fun_prop
    exact (continuous_const (y:=color g i) (X:=unitInterval)).prodMk c

private theorem poslen (g : ℕ) (c : Color g) : (0:ℝ)<length g c := by exact_mod_cast CircuitIndex.positive g c

private theorem step (g : ℕ) (i : Index g) : position g (i,1)=position g (next g i,0) := by
  obtain ⟨c,r⟩:=next_step g i
  apply Prod.ext c.symm
  change (↑(((rank g i:ℝ)+1)/(length g (color g i):ℝ)) : Clock)=
    ↑(((rank g (next g i):ℝ)+0)/(length g (color g (next g i)):ℝ))
  rw [c,r]
  split
  · rename_i h
    have E : (rank g i:ℝ)+1=(length g (color g i):ℝ) := by exact_mod_cast h
    simp [E,(poslen g _).ne',AddCircle.coe_period]
  · simp

private theorem bound_phase (g : ℕ) (i : Index g) (t : unitInterval) (h : t.val<1) :
    phase g i t ∈ Ico (0:ℝ) (0+1) := by
  have b : (rank g i:ℝ)+1≤length g (color g i) := by exact_mod_cast bound g i
  unfold phase; rw [zero_add]
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (poslen g _).le,
    (div_lt_one (poslen g _)).mpr (by linarith)⟩

private theorem inject_half (g : ℕ) (i j : Index g) (s t : unitInterval)
    (hs : s.val<1) (ht : t.val<1) (e : position g (i,s)=position g (j,t)) : i=j ∧ s=t := by
  have hc : color g i=color g j := congrArg Prod.fst e
  have et := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bound_phase g i s hs) (bound_phase g j t ht)).mp (congrArg Prod.snd e)
  unfold phase at et
  rw [hc] at et
  have a := (div_left_inj₀ (poslen g (color g j)).ne').mp et
  have r : rank g i=rank g j := by
    rcases lt_trichotomy (rank g i) (rank g j) with lt|eqn|lt
    · have E : (rank g i:ℝ)+1≤rank g j := by exact_mod_cast lt
      linarith [s.property.1,t.property.1]
    · exact eqn
    · have E : (rank g j:ℝ)+1≤rank g i := by exact_mod_cast lt
      linarith [s.property.1,t.property.1]
  have I := congrArg Fin.val (decode g i)
  have J := congrArg Fin.val (decode g j)
  unfold unrank at I J
  dsimp only at I J
  change (if (color g i).val=0 then if rank g i=PageOrder.count g then 2*g else PageOrder.visit g (rank g i) else 2*g-1)=i.val at I
  change (if (color g j).val=0 then if rank g j=PageOrder.count g then 2*g else PageOrder.visit g (rank g j) else 2*g-1)=j.val at J
  rw [hc,r] at I
  exact ⟨Fin.ext (I.symm.trans J),Subtype.ext (by rw [r] at a; exact add_left_cancel a)⟩

private theorem first_half (g : ℕ) (hg : 0<g) (x : Index g × unitInterval) :
    ∃ y : Index g × unitInterval, y.2.val<1 ∧ position g x=position g y ∧ cover g hg x=cover g hg y := by
  rcases x with ⟨i,t⟩
  by_cases h : t.val<1
  · exact ⟨(i,t),h,rfl,rfl⟩
  · have e : t=1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt h))
    subst t
    exact ⟨(next g i,0),by norm_num,step g i,successor g hg i⟩

theorem fibers (g : ℕ) (hg : 0<g) (x y : Index g × unitInterval) :
    cover g hg x = cover g hg y ↔ position g x = position g y := by
  obtain ⟨⟨i,s⟩,hs,xp,xc⟩ := first_half g hg x
  obtain ⟨⟨j,t⟩,ht,yp,yc⟩ := first_half g hg y
  rw [xc,yc,xp,yp]
  constructor
  · intro e
    rcases (ArcFibers.fiber g hg i j s t).mp e with ⟨rfl,rfl⟩|⟨rfl,_,_⟩|⟨_,rfl,_⟩
    · rfl
    · exact False.elim (lt_irrefl _ hs)
    · exact False.elim (lt_irrefl _ ht)
  · intro e
    obtain ⟨rfl,rfl⟩ := inject_half g i j s t hs ht e
    rfl

theorem position_surjective (g : ℕ) : Surjective (position g) := by
  rintro ⟨c,z⟩
  let u := AddCircle.equivIco (1:ℝ) 0 z
  let y:=u.val*(length g c:ℝ)
  have Y : 0≤y := mul_nonneg u.property.1 (poslen g c).le
  have ly : y<(length g c:ℝ) := by
    have A : u.val<1 := by simpa using u.property.2
    simpa [y] using mul_lt_mul_of_pos_right A (poslen g c)
  let n : Fin (length g c) := ⟨⌊y⌋₊,(Nat.floor_lt Y).mpr ly⟩
  have hn : (n.val:ℝ)≤y := Nat.floor_le Y
  have nh : y<(n.val:ℝ)+1 := Nat.lt_floor_add_one _
  let t : unitInterval := ⟨y-(n.val:ℝ),sub_nonneg.mpr hn,by linarith⟩
  obtain ⟨C,R⟩:=encode g c n
  refine ⟨(unrank g c n,t),Prod.ext C ?_⟩
  change (↑(((rank g (unrank g c n):ℝ) + (y-(n.val:ℝ)))/(length g (color g (unrank g c n)):ℝ)) : Clock)=z
  rw [C,R,add_sub_cancel,show y/(length g c:ℝ)=u.val by exact mul_div_cancel_right₀ _ (poslen g c).ne']
  exact AddCircle.coe_equivIco

private def coordinates (g : ℕ) (hg : 0<g) (x : PageBoundary.perimeter g) :=
  position g ((cover_surjective g hg x).choose)
private theorem coordinates_arc (g : ℕ) (hg : 0<g) (x : Index g × unitInterval) :
    coordinates g hg (cover g hg x)=position g x :=
  (fibers g hg _ x).mp (cover_surjective g hg _).choose_spec

/-- A single circle for even genus, and precisely two circles for odd genus,
with the position of every closed free arc fixed by its endpoint mark. -/
def equivalence (g : ℕ) (hg : 0<g) : PageBoundary.perimeter g ≃ₜ Color g × Clock := by
  let t2 := page_t2 g
  let comp := (cover_surjective g hg).compactSpace (cover g hg).continuous
  let E := Equiv.ofBijective (coordinates g hg) (show Bijective (coordinates g hg) from ⟨by
    intro x y e
    obtain ⟨a,rfl⟩:=cover_surjective g hg x
    obtain ⟨b,rfl⟩:=cover_surjective g hg y
    rw [coordinates_arc,coordinates_arc] at e
    exact (fibers g hg a b).mpr e,by
    intro z
    obtain ⟨a,rfl⟩:=position_surjective g z
    exact ⟨cover g hg a,coordinates_arc g hg a⟩⟩)
  let Q : IsQuotientMap (cover g hg) := (cover g hg).continuous.isClosedMap.isQuotientMap
    (cover g hg).continuous (cover_surjective g hg)
  apply Continuous.homeoOfEquivCompactToT2 (f:=E)
  exact Q.continuous_iff.mpr ((position g).continuous.congr (fun x => (coordinates_arc g hg x).symm))

theorem equivalence_arc (g : ℕ) (hg : 0<g) (i : Index g) (t : unitInterval) :
    equivalence g hg (arc g hg i t) = (color g i,(phase g i t : Clock)) :=
  coordinates_arc g hg (i,t)

end EmbeddedSurfaces.Geometry.Seed.BoundaryCircles
#print axioms EmbeddedSurfaces.Geometry.Seed.BoundaryCircles.equivalence
#print axioms EmbeddedSurfaces.Geometry.Seed.BoundaryCircles.equivalence_arc
