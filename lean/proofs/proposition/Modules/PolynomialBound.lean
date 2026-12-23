import Target

-- Explicit polynomial threshold for the slope k+1.
-- Prior stronger slope result in trureturing: GaiserZavhorodko.eventualFixedK.
-- The symmetric pair argument builds on its k=2 problem note.

namespace SharpRado
variable {n K l : ℕ} {c : Fin n → Bool}

def Has (c : Fin n → Bool) (b : Bool) (x : ℕ) :=
  ∃ i : Fin n, i.val+1 = x ∧ c i = b

lemma col (c : Fin n → Bool) {x : ℕ} (hx : 0 < x) (ht : x ≤ n) :
    Has c true x ∨ Has c false x := by
  let i : Fin n := ⟨x-1,by omega⟩
  have hi : i.val+1 = x := by simp [i];omega
  cases h : c i
  · exact .inr ⟨i,hi,h⟩
  · exact .inl ⟨i,hi,h⟩

structure Bad (c : Fin n → Bool) (K l : ℕ) : Prop where
  red : ¬ GaiserZavhorodkoRado_redLkSolution (K+1) n c
  blue : ¬ GaiserZavhorodkoRado_blueUellSolution l n c

lemma noSum (bad : Bad c K l) {x y z : ℕ} (hx : Has c true x)
    (hy : Has c true y) (hz : Has c true z) (he : x + K*y = z) : False := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  obtain ⟨d,rfl,hd⟩ := hz
  let f : Fin (K+1) → Fin n := Fin.cons a (fun _ : Fin K => b)
  apply bad.red
  refine ⟨Fin.snoc f d,?_,?_⟩
  · change (∑ i : Fin (K+1), (((Fin.snoc f d : Fin (K+1+1) → Fin n) i.castSucc).val + 1)) =
      ((Fin.snoc f d : Fin (K+1+1) → Fin n) (Fin.last _)).val + 1
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    simpa [Fin.sum_univ_succ,f] using he
  · intro i
    cases i using Fin.lastCases with
    | last => simp [hd]
    | cast i => rw [Fin.snoc_castSucc]; cases i using Fin.cases <;> simp [f,ha,hb]

lemma noFrac (bad : Bad c K l) {x y z v : ℕ} (hx : Has c false x)
    (hy : Has c false y) (hz : Has c false z) (hv : Has c false v)
    (a b d : ℕ) (hl : l = a+b+d)
    (he : (a:ℚ)/x + (b:ℚ)/y + (d:ℚ)/z = 1/(v:ℚ)) : False := by
  obtain ⟨i,rfl,hi⟩ := hx
  obtain ⟨j,rfl,hj⟩ := hy
  obtain ⟨u,rfl,hu⟩ := hz
  obtain ⟨w,rfl,hw⟩ := hv
  subst l
  let g : Fin (a+b) → Fin n := Fin.append (fun _ : Fin a => i) (fun _ : Fin b => j)
  let f : Fin (a+b+d) → Fin n := Fin.append g (fun _ : Fin d => u)
  apply bad.blue
  refine ⟨Fin.snoc f w,?_,?_⟩
  · change (∑ t : Fin (a+b+d), (1:ℚ) /
      (((Fin.snoc f w : Fin (a+b+d+1) → Fin n) t.castSucc).val + 1 : ℕ)) =
      1 / (((Fin.snoc f w : Fin (a+b+d+1) → Fin n) (Fin.last _)).val + 1 : ℕ)
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.sum_univ_add,Fin.sum_univ_add]
    simpa [f,g,div_eq_mul_inv] using he
  · intro t
    cases t using Fin.lastCases with
    | last => simp [hw]
    | cast t =>
      rw [Fin.snoc_castSucc]
      cases t using Fin.addCases with
      | left t => cases t using Fin.addCases <;> simp [f,g,hi,hj]
      | right t => simp [f,hu]

end SharpRado

namespace SharpRado
variable {n K l v : ℕ} {c : Fin n → Bool}

lemma blueAdd (bad : Bad c K l) {x y z : ℕ} (hx : Has c true x)
    (hy : Has c true y) (he : x + K*y = z) (hp : 0 < z) (ht : z ≤ n) :
    Has c false z :=
  (col c hp ht).resolve_left (fun hz => noSum bad hx hy hz he)

/-- A blue short block forces a red center, whose two symmetric offsets give a contradiction. -/
lemma force (bad : Bad c K l) (hv : Has c false v) (vp : 0 < v) (vk : v ≤ K+1)
    (hn : n = (K+2)*l) (d t b : ℕ) (hr : Has c true (2*(v*(v+1))*d))
    (tp : 0 < t) (eq : l = t+2*b) (hb : K*v*d < b) (ht : 2*(K*v*d) ≤ t)
    (hlim : v*(v+1)*t ≤ n) : Has c true (v*(v+1)*t) := by
  let m := K*v*d
  let x := (v+1)*(2*b)
  have xl : (v+1)*l ≤ n := by rw [hn];exact Nat.mul_le_mul_right l (by omega)
  have bp : 0 < b := by omega
  have xp : 0 < x := by unfold x; positivity
  have xb : x ≤ n := (Nat.mul_le_mul_left _ (by omega : 2*b ≤ l)).trans xl
  rcases col c (by positivity) hlim with hr'|hc
  · exact hr'
  exfalso
  have half : 0 < b-m := by unfold m;omega
  have hm : b-m+m = b := Nat.sub_add_cancel hb.le
  have ht' : 2*m ≤ t := ht
  have red : Has c true x := by
    rcases col c xp xb with h|h
    · exact h
    exact False.elim (noFrac bad hc h h hv t b b (by omega) (by
      unfold x
      push_cast
      field_simp; ring))
  have hi : Has c false ((v+1)*(2*(b+m))) := by
    refine blueAdd bad red hr ?_ (by positivity) ?_
    · unfold x m; ring
    · exact (Nat.mul_le_mul_left _ (by omega : 2*(b+m) ≤ l)).trans xl
  have lo : Has c false ((v+1)*(2*(b-m))) := by
    rcases col c (by positivity) ((Nat.mul_le_mul_left _ (by omega : 2*(b-m) ≤ l)).trans xl) with h|h
    · exfalso
      apply noSum bad h hr red
      calc
        _ = (v+1)*(2*(b-m+m)) := by unfold m;ring
        _ = x := by rw [hm]
    · exact h
  apply noFrac bad hc lo hi hv t (b-m) (b+m) (by omega)
  push_cast
  field_simp; ring

end SharpRado

namespace SharpRado
variable {n K l v : ℕ} {c : Fin n → Bool}

lemma smallBlue (bad : Bad c K l) (hv : Has c false v) (vp : 0 < v) (vk : v ≤ K+1)
    (kp : 1 ≤ K) (hn : n = (K+2)*l) (d : ℕ) (dp : 0 < d)
    (lim : 16*K*(2*(v*(v+1))*d) ≤ l) : Has c false (2*(v*(v+1))*d) := by
  let A := v*(v+1)
  let m := K*v*d
  have mp : 0 < m := by unfold m;positivity
  have kd : K*d ≤ m := by
    unfold m; exact Nat.mul_le_mul_right _ (by nlinarith)
  have hm : 32*m ≤ l := by
    apply le_trans _ lim
    unfold m
    calc
      _ = 32*K*v*d := by ring
      _ ≤ 32*K*v*d*(v+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  have hh : 2*A*d ≤ n := calc
    _ ≤ 16*K*(2*(v*(v+1))*d) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ l := lim
    _ ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ (by omega)
  rcases col c (by unfold A;positivity) hh with hr|hb
  swap
  · exact hb
  exfalso
  have step (t : ℕ) (ht : 2*m ≤ t) (hu : t ≤ 4*m+3) (htp : t%2 = l%2) :
      Has c true (A*t) := by
    apply force bad hv vp vk hn d t ((l-t)/2) hr (by omega) (by omega) (by change m < _;omega) ht
    change A*t ≤ n
    calc
      _ ≤ A*(7*m) := Nat.mul_le_mul_left _ (by omega)
      _ = v*(7*K*A*d) := by unfold m;ring
      _ ≤ (K+2)*l := Nat.mul_le_mul (by omega) (le_trans (by unfold A;linarith only [Nat.zero_le (K*v*v*d),Nat.zero_le (K*v*d)]) lim)
      _ = n := hn.symm
  let t := 2*m + 2 + l%2
  have h1 := step t (by unfold t;omega) (by unfold t;omega) (by unfold t;omega)
  have h2 := step (t+2*(K*d)) (by unfold t;omega) (by unfold t;omega) (by unfold t;omega)
  exact noSum bad h1 hr h2 (by ring)

end SharpRado

namespace SharpRado
variable {n K l v : ℕ} {c : Fin n → Bool}

/-- Split some equal fractions into pairs to hit the prescribed length. -/
lemma fill (bad : Bad c K l) (hv : Has c false v) (vp : 0 < v) (vk : v ≤ K+1)
    (kp : 1 ≤ K) (hn : n = (K+2)*l) (Q N R t h M : ℕ)
    (hM : M = 2*(v*(v+1))) (ht : 0 < t) (hp : 0 < R)
    (he : N = v*Q+R) (hlen : l = h+Q*t) (hh : M*R ≤ h)
    (hsize : 32*K*v*N*h ≤ l*R) (hb : N*t ≤ n) :
    Has c true (N*t) := by
  have mp : 0 < M := by rw [hM];positivity
  have np : 0 < N := by omega
  let d := h/(M*R)
  have dp : 0 < d := Nat.div_pos hh (by positivity)
  let z := h%(M*R)
  have hz : z < M*R := Nat.mod_lt _ (by positivity)
  have hd : z+M*R*d = h := Nat.mod_add_div _ _
  have hz' : z ≤ M*R*d := hz.le.trans (Nat.le_mul_of_pos_right _ dp)
  let p := M*(v*N*d)
  have hp2 : 16*K*(2*p) ≤ l := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = 32*K*v*N*(M*R*d) := by unfold p;ring
      _ ≤ 32*K*v*N*h := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hsize
  have cp : Has c false p := by
    unfold p; rw [hM]
    apply smallBlue bad hv vp vk kp hn _ (by positivity)
    rw [← hM]
    change 16*K*p ≤ l
    rw [show 16*K*(2*p) = 2*(16*K*p) by ring] at hp2
    omega
  have cp' : Has c false (2*p) := by
    rw [show 2*p = 2*(v*(v+1))*(2*(v*N*d)) by unfold p;rw [hM];ring]
    apply smallBlue bad hv vp vk kp hn _ (by positivity)
    rw [← hM, show M*(2*(v*N*d)) = 2*p by unfold p;ring]
    exact hp2
  rcases col c (by positivity) hb with hr|hc
  · exact hr
  exfalso
  apply noFrac bad cp cp' hc hv (M*R*d-z) (2*z) (Q*t) (by omega)
  rw [Nat.cast_sub hz']
  unfold p
  push_cast
  have heq : (N:ℚ) = v* (Q:ℚ)+R := by exact_mod_cast he
  field_simp; rw [heq]; ring

end SharpRado

namespace SharpRado
variable {n K l v : ℕ} {c : Fin n → Bool}

def J (K : ℕ) := 100*(K+1)^2+1
def cutoff (K v r : ℕ) :=
  let Q := 2*J K
  let N := v*Q+J K
  Q*(N+2)*(N+2+2*(v*(v+1))+K*r)

/-- Consecutive scales yield two red points separated by K copies of a red summand. -/
lemma forbid (bad : Bad c K l) (hv : Has c false v) (vp : 0 < v) (vk : v ≤ K+1)
    (kp : 1 ≤ K) (hn : n = (K+2)*l) (r : ℕ) (hr : Has c true r)
    (hl : cutoff K v r ≤ l) : False := by
  let j := J K
  let Q := 2*j
  let N := v*Q+j
  let M := 2*(v*(v+1))
  let δ := K*r
  have jp : 1 ≤ j := by unfold j J;omega
  have qp : 0 < Q := by unfold Q;omega
  have np : 0 < N := by unfold N;omega
  have qm : j+1 ≤ Q := by unfold Q;omega
  have scale : 96*K*v ≤ j := by
    unfold j J
    nlinarith [Nat.mul_le_mul_left K vk]
  let u := l/(Q*(N+2))
  have ul : N+2+M+δ ≤ u := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < Q*(N+2))).mpr
    rw [Nat.mul_comm]
    exact hl
  have low : Q*((N+2)*u) ≤ l := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have high : l < Q*((N+2)*(u+1)) := by
    rw [← Nat.mul_assoc]
    have hb := Nat.mod_lt l (by positivity : 0 < Q*(N+2))
    have hx : l%(Q*(N+2))+Q*(N+2)*u = l := Nat.mod_add_div _ _
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have red (Y R t : ℕ) (ye : Y = v*Q+R) (yr : j ≤ R) (rr : R ≤ Q) (rr' : R ≤ j+1)
      (tr : N*u+δ ≤ t) (ts : t ≤ (N+1)*u+δ) : Has c true (Y*t) := by
    have yy : Y ≤ N+2 := by unfold N; omega
    have up : 0 < u := by omega
    have tp : 0 < t := lt_of_lt_of_le (by positivity) tr
    have us : t+M ≤ (N+2)*u := by
      rw [Nat.add_mul] at ts ⊢
      omega
    have hq := (Nat.mul_le_mul_left Q us).trans low
    rw [Nat.mul_add] at hq
    have hb : M*R ≤ l-Q*t := by
      have hh : M*R ≤ Q*M := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M rr
      omega
    have hu : l-Q*t ≤ 3*Q*u := by
      have hx : (N+2)*(u+1) ≤ t+3*u := by nlinarith
      have hh := high.le.trans (Nat.mul_le_mul_left Q hx)
      rw [Nat.mul_add,show Q*(3*u) = 3*Q*u by ring] at hh
      omega
    have hsize : 32*K*v*Y*(l-Q*t) ≤ l*R := calc
      _ ≤ 32*K*v*Y*(3*Q*u) := Nat.mul_le_mul_left _ hu
      _ = (96*K*v)*(Q*(Y*u)) := by ring
      _ ≤ R*l := Nat.mul_le_mul (scale.trans yr)
        ((Nat.mul_le_mul_left Q (Nat.mul_le_mul_right u yy)).trans low)
      _ = _ := Nat.mul_comm _ _
    have hy : Y ≤ (K+2)*Q := by
      have hz := Nat.mul_le_mul_right Q vk
      rw [show K+2 = K+1+1 by omega,Nat.add_mul,one_mul]
      omega
    have ht : Y*t ≤ n := calc
      _ ≤ (K+2)*Q*t := Nat.mul_le_mul_right _ hy
      _ = (K+2)*(Q*t) := Nat.mul_assoc _ _ _
      _ ≤ (K+2)*l := Nat.mul_le_mul_left _ (by omega)
      _ = n := hn.symm
    exact fill bad hv vp vk kp hn Q Y R t (l-Q*t) M rfl tp (by omega) ye
      (by omega) hb hsize ht
  have h1 := red N j ((N+1)*u+δ) rfl le_rfl (by omega) (by omega) (by nlinarith) le_rfl
  have h2 := red (N+1) (j+1) (N*u+δ) (by unfold N;omega) (by omega) qm le_rfl le_rfl (by nlinarith)
  exact noSum bad h1 hr h2 (by unfold δ;ring)

end SharpRado

namespace SharpRado

lemma repeated {n K l v : ℕ} {c : Fin n → Bool} (bad : Bad c K l)
    (hv : Has c false v) (vp : 0 < v) (lp : 0 < l) (ht : v*l ≤ n) :
    Has c true (v*l) := by
  rcases col c (by positivity) ht with h|h
  · exact h
  exfalso
  apply noFrac bad h h h hv l 0 0 (by omega)
  push_cast
  field_simp; ring

lemma allLarge (K l : ℕ) (kp : 1 ≤ K) (lp : 2 ≤ l)
    (h1 : cutoff K 1 (K+1) ≤ l) (h2 : cutoff K (K+1) 1 ≤ l) :
    GaiserZavhorodkoRado_offDiagonalRadoProperty (K+1) l ((K+2)*l) := by
  intro c
  by_contra! hh
  have bad : Bad c K l := ⟨hh.1,hh.2⟩
  have hb : (K+1)*l ≤ (K+2)*l := Nat.mul_le_mul_right _ (by omega)
  have hk : K+1 ≤ (K+2)*l := (Nat.le_mul_of_pos_right _ (by omega : 0 < l)).trans hb
  rcases col c (by decide : 0 < 1) (by omega) with hr|hv
  · have h := blueAdd bad hr hr (by ring : 1 + K*1 = K+1) (by omega) hk
    exact forbid bad h (by omega) le_rfl kp rfl 1 hr h2
  · have hl : Has c true l := by
      simpa using repeated bad hv (by decide) (by omega) (by nlinarith)
    have hblue := blueAdd bad hl hl (by ring : l + K*l = (K+1)*l) (by positivity) hb
    rcases col c (by omega : 0 < K+1) hk with hr|hu
    · exact forbid bad hv (by decide) (by omega) kp rfl (K+1) hr h1
    · exact noFrac bad hblue hblue hblue hu l 0 0 (by omega) (by
        have : 0 < l := by omega
        push_cast
        field_simp; ring)

lemma eventual (k : ℕ) (hk : 3 ≤ k) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ l : ℕ, L ≤ l →
      GaiserZavhorodkoRado_offDiagonalRadoNumber k l ≤ (k+1)*l := by
  obtain ⟨K,rfl⟩ : ∃ K, k = K+1 := ⟨k-1,by omega⟩
  refine ⟨max 2 (max (cutoff K 1 (K+1)) (cutoff K (K+1) 1)),by omega,?_⟩
  intro l hl
  have h := allLarge K l (by omega) (by omega) (by omega) (by omega)
  have hp : 0 < l := by omega
  classical
  unfold GaiserZavhorodkoRado_offDiagonalRadoNumber
  split
  · apply Nat.find_min'
    exact ⟨by positivity,h⟩
  · omega
end SharpRado
