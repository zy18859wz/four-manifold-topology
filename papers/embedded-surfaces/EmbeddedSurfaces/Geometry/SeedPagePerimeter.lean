import EmbeddedSurfaces.Geometry.SeedPageGaps

/-! Travel around the physical square from its south midpoint. The closed
free arcs include the long arc around the three unglued edges. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.PagePerimeter
open ProductMarking HeightBall PageGaps
variable {g : ℕ}
private def clip (x : ℝ) := max (-1) (min 1 x)
private theorem clip_bds (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
private def rx (a : ℝ) := clip (max (2-|a-3|) (-a-3))
private def ry (a : ℝ) := clip (2-|a-1|)
def rim : C(ℝ,Square) where
  toFun a := ⟨(rx a,ry a),by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨clip_bds _,clip_bds _⟩⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold rx ry clip; fun_prop

theorem rim_top {a : ℝ} (h : a∈Icc (0:ℝ) 2) : (rim a).val = (a-1,1) := by
  change (rx a,ry a) = _
  have h₁ : |a-3|=3-a := by rw [abs_of_nonpos (by linarith [h.2])]; ring
  have h₂ : |a-1|≤1 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  simp [rx,ry,clip,h₁,max_eq_left (show -a-3 ≤ 2-(3-a) by linarith [h.1]),
    min_eq_right (show 2-(3-a) ≤ 1 by linarith [h.2]),max_eq_right (show -1 ≤ 2-(3-a) by linarith [h.1]),
    min_eq_left (show 1 ≤ 2-|a-1| by linarith),(by norm_num : (-1:ℝ)≤1)]
  ring

theorem rim_norm {a : ℝ} (h : a∈Icc (-3:ℝ) 5) : ‖(rim a).val‖=1 := by
  apply le_antisymm (mem_closedBall_zero_iff.mp (rim a).property)
  change 1 ≤ max |rx a| |ry a|
  have clip_low (z : ℝ) (e : z≤ -1) : clip z = -1 := max_eq_left (le_trans (min_le_right ..) e)
  have clip_high (z : ℝ) (e : 1≤z) : clip z=1 := by simp [clip,min_eq_left e]
  by_cases l : a≤ -2
  · have H : ry a = -1 := clip_low _ (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [H]; simpa using (le_max_right |rx a| |(-1:ℝ)|)
  by_cases m : a≤0
  · have H : rx a = -1 := clip_low _ (max_le (by rw [abs_of_nonpos (by linarith)]; linarith) (by linarith))
    rw [H]; simp
  by_cases n : a≤2
  · have H := congrArg Prod.snd (rim_top ⟨by linarith,n⟩)
    change ry a = 1 at H; simp [H]
  by_cases k : a≤4
  · have t : |a-3|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have H : rx a=1 := clip_high _ ((show 1 ≤ 2 - |a-3| by linarith).trans (le_max_left ..))
    simp [H]
  · have H : ry a = -1 := clip_low _ (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp [H]

def tag (i : Fin g) (b : Bool) (u : unitInterval) := 1+(port i b u).val.1
theorem tag_of_port {a : ℝ} {i : Fin g} {b : Bool} {u : unitInterval}
    (e : rim a = port i b u) : a=tag i b u := by
  have eqy := congrArg (fun q : Square => q.val.2) e
  change clip (2-|a-1|)=1 at eqy
  have ha : 1 ≤ 2-|a-1| := by
    by_contra! h
    exact (max_lt (by norm_num : (-1:ℝ)<1) (lt_of_le_of_lt (min_le_right _ _) h)).ne eqy
  have hab : |a-1|≤1 := by linarith
  have T : a∈Icc (0:ℝ) 2 := ⟨by linarith [(abs_le.mp hab).1],by linarith [(abs_le.mp hab).2]⟩
  have ex := congrArg (fun q : Square => q.val.1) e
  change (rim a).val.1 = _ at ex; rw [rim_top T] at ex
  unfold tag; linarith

def left (g k : ℕ) := 1 + ((position k:ℝ)-1)/(16*radius g)
def right (g k : ℕ) := 1 + ((position k:ℝ)+1)/(16*radius g)
private theorem den (g : ℕ) : 0 < 16*radius g := mul_pos (by norm_num) (radius_pos g)
theorem mark_bounds {k : ℕ} (h : k<2*g) : 0<left g k ∧ left g k < right g k ∧ right g k <2 := by
  have h₀ : 1 ≤ position k := by unfold position; omega
  have h₁ : position k+1 < 48*(g+1) := by unfold position; omega
  have a : (1:ℝ) ≤ position k := by exact_mod_cast h₀
  have b : (position k:ℝ)+1 < 48*((g:ℝ)+1) := by exact_mod_cast h₁
  unfold left right
  refine ⟨by linarith [div_nonneg (sub_nonneg.mpr a) (den g).le], by gcongr <;> first | exact den g | linarith,?_⟩
  have H := (div_lt_one (den g)).mpr (show (position k:ℝ)+1<16*radius g by unfold radius; linarith)
  linarith

theorem separated {k j : ℕ} (h : k<j) : right g k < left g j := by
  have H : (position k:ℝ)+10 ≤ position j := by exact_mod_cast position_gap h
  unfold left right; gcongr <;> first | exact den g | linarith

theorem tag_bounds (i : Fin g) (b : Bool) (u : unitInterval) :
    left g (slot i b) ≤ tag i b u ∧ tag i b u ≤ right g (slot i b) := by
  obtain ⟨l,r⟩ := port_bounds i b u
  exact ⟨add_le_add_right ((div_le_iff₀ (den g)).mpr l) 1,add_le_add_right ((le_div_iff₀ (den g)).mpr r) 1⟩

theorem left_port (i : Fin g) (b : Bool) : rim (left g (slot i b)) = port i b (leftParam b) := by
  have m := mark_bounds (slot_lt i b)
  apply Subtype.ext
  rw [rim_top ⟨m.1.le,(m.2.1.trans m.2.2).le⟩]
  refine Prod.ext ?_ rfl
  cases b
  · change left g _-1=(_-1+2*0)/_; simp [left]
  · change left g _-1=(_-1+2*(1-1))/_; simp [left]

theorem right_port (i : Fin g) (b : Bool) : rim (right g (slot i b)) = port i b (rightParam b) := by
  have m := mark_bounds (slot_lt i b)
  apply Subtype.ext
  rw [rim_top ⟨(m.1.trans m.2.1).le,m.2.2.le⟩]
  refine Prod.ext ?_ rfl
  cases b
  · change right g _-1=(_-1+2*1)/_; simp [right]; ring
  · change right g _-1=(_-1+2*(1-0))/_; simp [right]; ring

def On (g : ℕ) (a : ℝ) := ∀ t : unitInterval, ((actual g).symm (Quotient.mk _ (rim a),t)).val ∈ surface g
def node (g : ℕ) (a : ℝ) (h : On g a) : Side g := ⟨Quotient.mk _ (rim a),h⟩

structure Edge (g : ℕ) (a b : ℝ) : Prop where
  lower : -3≤a
  strict : a<b
  upper : b≤5
  free : ∀ i : Fin g, ∀ c u, tag i c u ∉ Ioo a b

namespace Edge
variable {a b : ℝ} (e : Edge g a b)
def slide (a b : ℝ) (t : unitInterval) := a+t.val*(b-a)
include e
theorem along (t : unitInterval) : On g (slide a b t) := by
  intro s
  let f (u : unitInterval) := level g ((actual g).symm (Quotient.mk _ (rim (slide a b u)),s)).val
  have cs : Continuous (slide a b) := by unfold slide; fun_prop
  have cf : Continuous f := (level_smooth g).continuous.comp (continuous_subtype_val.comp
    ((actual g).symm.continuous.comp ((continuous_quotient_mk'.comp (rim.continuous.comp cs)).prodMk continuous_const)))
  have dense : Dense {t : unitInterval | 0<t.val ∧ t.val<1} := PageGaps.unit_dense
  apply (Set.EqOn.closure (s:={u : unitInterval | 0<u.val ∧ u.val<1}) (f:=f) (g:=fun _=>0) ?_ cf continuous_const) (dense t)
  intro u hu
  have h₁ : a < slide a b u := by unfold slide; linarith [mul_pos hu.1 (sub_pos.mpr e.strict)]
  have h₂ : slide a b u < b := by unfold slide; nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr e.strict)]
  apply PageBoundary.edge_mem g _ (rim_norm ⟨e.lower.trans h₁.le,h₂.le.trans e.upper⟩) _ s
  intro i c v eqn
  exact e.free i c v (tag_of_port eqn ▸ (show slide a b u ∈ Ioo a b from ⟨h₁,h₂⟩))

theorem start : On g a := by simpa [slide] using e.along 0
theorem finish : On g b := by simpa [slide] using e.along 1

def path : Path (node g a e.start) (node g b e.finish) where
  toFun t := node g _ (e.along t)
  continuous_toFun := by
    have h : Continuous (slide a b) := by unfold slide; fun_prop
    exact Continuous.subtype_mk (continuous_quotient_mk'.comp (rim.continuous.comp h)) _
  source' := Subtype.ext (congrArg (fun x : ℝ => Quotient.mk _ (rim x)) (by simp [slide]))
  target' := Subtype.ext (congrArg (fun x : ℝ => Quotient.mk _ (rim x)) (by simp [slide]))

end Edge

theorem gapEdge {k : ℕ} (hk : k+1<2*g) : Edge g (right g k) (left g (k+1)) where
  lower := by have h := mark_bounds (show k<2*g by omega); linarith [h.1,h.2.1]
  strict := separated (Nat.lt_succ_self _)
  upper := by have h := mark_bounds hk; linarith [h.2.1,h.2.2]
  free i b u h := by
    have B := tag_bounds i b u; have M := mark_bounds (slot_lt i b)
    rcases lt_trichotomy (slot i b) k with lt|eqn|lt
    · linarith [separated (g:=g) lt,h.1,B.2,(mark_bounds (show k<2*g by omega)).2.1]
    · rw [eqn] at B; linarith [h.1,B.2]
    · rcases (show k+1≤slot i b by omega).lt_or_eq with lt|eqn
      · linarith [separated (g:=g) lt,h.2,B.1,(mark_bounds hk).2.1]
      · rw [←eqn] at B; linarith [h.2,B.1]

theorem initial (g : ℕ) (h : 0<g) : Edge g (-3) (left g 0) where
  lower := le_rfl
  strict := by linarith [(mark_bounds (show 0<2*g by omega)).1]
  upper := by have H:=mark_bounds (show 0<2*g by omega); linarith [H.2.1,H.2.2]
  free i b u H := by
    have B := (tag_bounds i b u).1
    by_cases e : slot i b=0
    · rw [e] at B; linarith [H.2]
    · have := separated (g:=g) (show 0<slot i b by omega)
      linarith [(mark_bounds (show 0<2*g by omega)).2.1,H.2]

theorem terminal (g : ℕ) (k : ℕ) (h : k+1=2*g) : Edge g (right g k) 5 where
  lower := by have H:=mark_bounds (show k<2*g by omega); linarith [H.1,H.2.1]
  strict := by linarith [(mark_bounds (show k<2*g by omega)).2.2]
  upper := le_rfl
  free i b u H := by
    have B := (tag_bounds i b u).2
    have lt := slot_lt i b
    by_cases e : slot i b=k
    · rw [e] at B; linarith [H.1]
    · have := separated (g:=g) (show slot i b<k by omega)
      linarith [(mark_bounds (show k<2*g by omega)).2.1,H.1]

theorem pair_nodes (i : Fin g) (b : Bool) (l : On g (left g (slot i b)))
    (r : On g (right g (slot i (!b)))) :
    node g _ l = node g _ r := by
  apply Subtype.ext
  change Quotient.mk _ (rim _) = Quotient.mk _ (rim _)
  rw [left_port,right_port]
  exact Quotient.sound (Or.inr ⟨i,b,leftParam b,rfl,by simp [rightParam]⟩)

theorem rim_south : (rim (-3)).val=(0,-1) := by
  change (rx (-3),ry (-3))=_; norm_num [rx,ry,clip]

theorem rim_five : (rim 5).val=(0,-1) := by
  change (rx 5,ry 5)=_; norm_num [rx,ry,clip]

theorem south_nodes (a : On g 5) (b : On g (-3)) : node g 5 a = node g (-3) b := by
  apply Subtype.ext
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change (rx 5,ry 5)=(rx (-3),ry (-3))
  norm_num [rx,ry,clip]

/-- The five pieces of the parametrized rim cover the whole square boundary. -/
theorem rim_surjective (q : Square) (hq : ‖q.val‖=1) :
    ∃ a ∈ Icc (-3:ℝ) 5, rim a=q := by
  obtain ⟨⟨x,y⟩,mem⟩ := q
  change max |x| |y| = 1 at hq
  have bbox := max_le_iff.mp hq.le
  obtain ⟨x₀,x₁⟩ := abs_le.mp bbox.1
  obtain ⟨y₀,y₁⟩ := abs_le.mp bbox.2
  have ends : x=1 ∨ x= -1 ∨ y=1 ∨ y= -1 := by
    rcases le_total |x| |y| with e|e
    · rw [max_eq_right e] at hq; exact Or.inr (Or.inr ((abs_eq (by norm_num)).mp hq))
    · rw [max_eq_left e] at hq; rcases (abs_eq (by norm_num)).mp hq with h|h <;> tauto
  rcases ends with rfl|rfl|rfl|rfl
  · refine ⟨3-y,⟨by linarith,by linarith⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    change rx _=_; unfold rx clip; rw [show (3-y)-3= -y by ring,abs_neg]
    rw [min_eq_left ((show 1≤2-|y| by linarith [bbox.2]).trans (le_max_left _ _))]; norm_num
    change ry _=_; unfold ry clip; rw [abs_of_nonneg (by linarith),show 2-(3-y-1)=y by ring,min_eq_right y₁,max_eq_right y₀]
  · refine ⟨y-1,⟨by linarith,by linarith⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    change rx _=_; unfold rx clip; rw [abs_of_nonpos (by linarith)]
    exact max_eq_left ((min_le_right _ _).trans (max_le (by linarith) (by linarith)))
    change ry _=_; unfold ry clip; rw [abs_of_nonpos (by linarith),show 2- -(y-1-1)=y by ring,min_eq_right y₁,max_eq_right y₀]
  · exact ⟨x+1,⟨by linarith,by linarith⟩,Subtype.ext (by rw [rim_top ⟨by linarith,by linarith⟩]; simp)⟩
  · by_cases h : x≤0
    · refine ⟨-x-3,⟨by linarith,by linarith⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
      change rx _=_; unfold rx clip; rw [abs_of_nonpos (by linarith),max_eq_right (show 2- -(-x-3-3)≤ -(-x-3)-3 by linarith),show -(-x-3)-3=x by ring,min_eq_right x₁,max_eq_right x₀]
      change ry _=_; unfold ry clip; rw [abs_of_nonpos (by linarith)]; exact max_eq_left ((min_le_right _ _).trans (by linarith))
    · refine ⟨5-x,⟨by linarith,by linarith⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
      change rx _=_; unfold rx clip; rw [abs_of_nonneg (by linarith),max_eq_left (show -(5-x)-3 ≤ 2-(5-x-3) by linarith),show 2-(5-x-3)=x by ring,min_eq_right x₁,max_eq_right x₀]
      change ry _=_; unfold ry clip; rw [abs_of_nonneg (by linarith)]; exact max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem rim_pieces (a : ℝ) (h : a∈Icc (-3:ℝ) 5) :
    (a∈Icc (-3:ℝ) (-2) ∧ (rim a).val=(-a-3,-1)) ∨
    (a∈Icc (-2:ℝ) 0 ∧ (rim a).val=(-1,a+1)) ∨
    (a∈Icc (0:ℝ) 2 ∧ (rim a).val=(a-1,1)) ∨
    (a∈Icc (2:ℝ) 4 ∧ (rim a).val=(1,3-a)) ∨
    (a∈Icc (4:ℝ) 5 ∧ (rim a).val=(5-a,-1)) := by
  rcases h with ⟨h₀,h₁⟩
  by_cases c : a≤ -2
  · left; refine ⟨⟨h₀,c⟩,Prod.ext ?_ ?_⟩
    · change clip (max _ _) = _; unfold clip; rw [abs_of_nonpos (by linarith),
        max_eq_right (show 2- -(a-3) ≤ -a-3 by linarith), min_eq_right (by linarith : -a-3≤1),max_eq_right (by linarith : -1≤ -a-3)]
    · change clip (2-|a-1|) = -1; unfold clip; rw [abs_of_nonpos (by linarith)]; exact max_eq_left ((min_le_right _ _).trans (by linarith))
  right
  by_cases d : a≤0
  · left; refine ⟨⟨by linarith,d⟩,Prod.ext ?_ ?_⟩
    · change clip (max _ _) = -1; unfold clip; rw [abs_of_nonpos (by linarith)]; exact max_eq_left ((min_le_right _ _).trans (max_le (by linarith) (by linarith)))
    · change clip (2-|a-1|) = a+1; unfold clip; rw [abs_of_nonpos (by linarith),show 2- -(a-1)=a+1 by ring,min_eq_right (by linarith : a+1≤1),max_eq_right (by linarith : -1≤a+1)]
  right
  by_cases e : a≤2
  · exact Or.inl ⟨⟨by linarith,e⟩,rim_top ⟨by linarith,e⟩⟩
  right
  by_cases f : a≤4
  · left; refine ⟨⟨by linarith,f⟩,Prod.ext ?_ ?_⟩
    · change clip (max (2-|a-3|) _) = 1; unfold clip
      have hh : |a-3|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
      rw [min_eq_left ((show 1≤2-|a-3| by linarith).trans (le_max_left _ _))]; norm_num
    · change clip (2-|a-1|) = 3-a; unfold clip; rw [abs_of_nonneg (by linarith),show 2-(a-1)=3-a by ring,min_eq_right (by linarith : 3-a≤1),max_eq_right (by linarith : -1≤3-a)]
  · right; refine ⟨⟨by linarith,h₁⟩,Prod.ext ?_ ?_⟩
    · change clip (max (2-|a-3|) _) = _; unfold clip; rw [abs_of_nonneg (by linarith),max_eq_left (show -a-3 ≤ 2-(a-3) by linarith),
        show 2-(a-3)=5-a by ring,min_eq_right (by linarith : 5-a≤1),max_eq_right (by linarith : -1≤5-a)]
    · change clip (2-|a-1|) = -1; unfold clip; rw [abs_of_nonneg (by linarith)]; exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The only repetition before disk-port gluing is the split at the south midpoint. -/
theorem rim_fiber {a b : ℝ} (ha : a∈Icc (-3:ℝ) 5) (hb : b∈Icc (-3:ℝ) 5) (eqn : rim a=rim b) :
    a=b ∨ (a= -3 ∧ b=5) ∨ (a=5 ∧ b= -3) := by
  have E := congrArg Subtype.val eqn
  rcases rim_pieces a ha with ⟨⟨a₀,a₁⟩,A⟩|⟨⟨a₀,a₁⟩,A⟩|⟨⟨a₀,a₁⟩,A⟩|⟨⟨a₀,a₁⟩,A⟩|⟨⟨a₀,a₁⟩,A⟩ <;>
    rcases rim_pieces b hb with ⟨⟨b₀,b₁⟩,B⟩|⟨⟨b₀,b₁⟩,B⟩|⟨⟨b₀,b₁⟩,B⟩|⟨⟨b₀,b₁⟩,B⟩|⟨⟨b₀,b₁⟩,B⟩ <;>
    rw [A,B,Prod.mk.injEq] at E <;>
    first | (left; linarith [E.1,E.2]) | (right; left; constructor <;> linarith [E.1,E.2]) | (right; right; constructor <;> linarith [E.1,E.2])

end EmbeddedSurfaces.Geometry.Seed.PagePerimeter
#print axioms EmbeddedSurfaces.Geometry.Seed.PagePerimeter.Edge.path
#print axioms EmbeddedSurfaces.Geometry.Seed.PagePerimeter.pair_nodes
