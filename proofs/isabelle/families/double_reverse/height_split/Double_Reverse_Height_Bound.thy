theory Double_Reverse_Height_Bound
  imports Double_Reverse_Fractional_Carry.Double_Reverse_Open_Tail
begin

text \<open>For an integer combination of an orthogonalized ordered basis, the
last nonzero coefficient cannot reduce its squared projection. The hypothesis
is the exact projection identity to be established from the Gram minors; it is
not an assertion that the supplied certificate has already been checked.\<close>

lemma nonzero_int_square:
  fixes n :: int
  assumes "n \<noteq> 0"
  shows "1 \<le> (of_int n :: real)^2"
proof -
  have a: "1 \<le> \<bar>n\<bar>" using assms by arith
  have b: "1 \<le> (\<bar>of_int n\<bar> :: real)" using a by simp
  have "(1::real)^2 \<le> \<bar>of_int n\<bar>^2" by (rule power_mono[OF b]) simp
  then show ?thesis by simp
qed

lemma height_last_nonzero_projection:
  fixes coefficient :: int and projected remainder threshold :: real
  assumes nz: "coefficient \<noteq> 0"
    and remainder: "0 \<le> remainder" and nonnegative: "0 \<le> threshold"
    and projection: "threshold < projected"
  shows "threshold < (of_int coefficient)^2 * projected + remainder"
proof -
  have one: "1 \<le> (of_int coefficient :: real)^2" by (rule nonzero_int_square[OF nz])
  have pos: "0 \<le> projected" using projection nonnegative by linarith
  have "projected \<le> (of_int coefficient :: real)^2 * projected"
    using mult_right_mono[OF one pos] by simp
  then show ?thesis using projection remainder by linarith
qed

text \<open>The fraction-free identity exposes the last-coordinate Gram
projection using only ring operations. Here a, b, c, d, e, f are the
entries of the symmetric Gram matrix in row order.\<close>

lemma gram_three_fraction_free:
  fixes a b c d e f x y z :: real
  defines "minor2 \<equiv> a*b-c*c"
    and "minor3 \<equiv> a*b*f + 2*c*d*e - a*e*e - b*d*d - f*c*c"
    and "quadratic \<equiv> a*x*x + b*y*y + f*z*z + 2*c*x*y + 2*d*x*z + 2*e*y*z"
  shows "a*minor2*quadratic = minor2*(a*x+c*y+d*z)^2 +
    (minor2*y+(a*e-c*d)*z)^2 + a*minor3*z^2"
  unfolding minor2_def minor3_def quadratic_def by (simp add: power2_eq_square algebra_simps)

lemma gram_three_last_coordinate:
  fixes a b c d e f x y z threshold :: real
  defines "minor2 \<equiv> a*b-c*c"
    and "minor3 \<equiv> a*b*f + 2*c*d*e - a*e*e - b*d*d - f*c*c"
    and "quadratic \<equiv> a*x*x + b*y*y + f*z*z + 2*c*x*y + 2*d*x*z + 2*e*y*z"
  assumes bound: "0 < a" "0 < minor2" "0 \<le> threshold"
    "threshold*minor2 \<le> minor3" "1 \<le> z^2"
  shows "threshold \<le> quadratic"
proof -
  have ident: "a*minor2*quadratic = minor2*(a*x+c*y+d*z)^2 +
    (minor2*y+(a*e-c*d)*z)^2 + a*minor3*z^2"
    using gram_three_fraction_free[where a=a and b=b and c=c and d=d and e=e and f=f and x=x and y=y and z=z]
    by (simp only: minor2_def minor3_def quadratic_def)
  have nonneg: "0 \<le> threshold*minor2" using bound by simp
  have m3: "0 \<le> minor3" using bound nonneg by linarith
  have lower: "a*minor3 \<le> a*minor3*z^2"
    using mult_left_mono[OF bound(5), of "a*minor3"] bound m3 by simp
  have strict: "a*minor2*threshold \<le> a*minor3"
    using mult_left_mono[OF bound(4), of a] bound(1) by (simp add: mult_ac)
  have sq1: "0 \<le> minor2*(a*x+c*y+d*z)^2" using bound by (simp add: zero_le_mult_iff)
  have sq2: "0 \<le> (minor2*y+(a*e-c*d)*z)^2" by (simp add: zero_le_mult_iff)
  have "a*minor2*threshold \<le> a*minor2*quadratic" using ident lower strict sq1 sq2 by linarith
  then show ?thesis using bound(1,2) by (simp add: mult_le_cancel_left)
qed

lemma gram_three_nonzero_integer_bound:
  fixes a b c d e f threshold :: real and x y z :: int
  defines "minor2 \<equiv> a*b-c*c"
    and "minor3 \<equiv> a*b*f + 2*c*d*e - a*e*e - b*d*d - f*c*c"
    and "quadratic \<equiv> a*(of_int x)^2 + b*(of_int y)^2 + f*(of_int z)^2 +
      2*c*(of_int x)*(of_int y) + 2*d*(of_int x)*(of_int z) +
      2*e*(of_int y)*(of_int z)"
  assumes bound: "0 < a" "0 < minor2" "0 \<le> threshold"
    "threshold \<le> a" "threshold*a \<le> minor2" "threshold*minor2 \<le> minor3"
    "x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0"
  shows "threshold \<le> quadratic"
proof (cases "z = 0")
  case False
  have one: "1 \<le> (of_int z :: real)^2"
    by (rule nonzero_int_square[OF False])
  show ?thesis using gram_three_last_coordinate[where a=a and b=b and c=c and d=d and e=e and f=f and x="of_int x" and y="of_int y" and z="of_int z" and threshold=threshold]
    bound one by (simp only: minor2_def minor3_def quadratic_def power2_eq_square mult.assoc)
next
  case True
  note z0 = True
  show ?thesis
  proof (cases "y = 0")
    case False
    have one: "1 \<le> (of_int y :: real)^2"
      by (rule nonzero_int_square[OF False])
    have ident: "a*quadratic = (a*(of_int x)+c*(of_int y))^2 + minor2*(of_int y)^2"
      using z0 unfolding quadratic_def minor2_def by (simp add: power2_eq_square algebra_simps)
    have sq: "0 \<le> (a*(of_int x)+c*(of_int y))^2" by (simp add: zero_le_mult_iff)
    have low: "minor2 \<le> minor2*(of_int y :: real)^2"
      using mult_left_mono[OF one, of minor2] bound(2) by simp
    have "a*threshold \<le> a*quadratic" using bound(5) low ident sq by (simp add: mult_ac; linarith)
    then show ?thesis using bound(1) by simp
  next
    case True
    note yz = True
    have x: "x \<noteq> 0" using bound z0 yz by blast
    have one: "1 \<le> (of_int x :: real)^2"
      by (rule nonzero_int_square[OF x])
    have "a \<le> a*(of_int x :: real)^2"
      using mult_left_mono[OF one, of a] bound(1) by simp
    then show ?thesis using bound(4) z0 yz unfolding quadratic_def by (simp; linarith)
  qed
qed

text \<open>The following upper bound is the independent decimal-error
obligation. The square-root bracket contributes at most H to the final
coordinate and the bounded mask tail contributes at most H/9.\<close>

lemma bounded_relation_vector_norm:
  fixes h a b d w :: real
  assumes "0 < h" "\<bar>a\<bar> \<le> h" "\<bar>b\<bar> \<le> h" "\<bar>d\<bar> \<le> h"
    "\<bar>w\<bar> \<le> 10*h/9"
  shows "a^2+b^2+d^2+w^2 < 7*h^2"
proof -
  have square_bound: "v^2 \<le> t^2" if "\<bar>v\<bar> \<le> t" "0 \<le> t" for v t :: real
  proof -
    have "\<bar>v\<bar>^2 \<le> t^2" by (rule power_mono[OF that(1)]) simp
    then show ?thesis by simp
  qed
  have a: "a^2 \<le> h^2" by (rule square_bound[OF assms(2)]) (use assms(1) in simp)
  have b: "b^2 \<le> h^2" by (rule square_bound[OF assms(3)]) (use assms(1) in simp)
  have d: "d^2 \<le> h^2" by (rule square_bound[OF assms(4)]) (use assms(1) in simp)
  have w: "w^2 \<le> (10*h/9)^2" by (rule square_bound[OF assms(5)]) (use assms(1) in simp)
  have hp: "0 < h^2" using assms(1) by simp
  have bound: "(10*h/9)^2 = (100/81)*h^2" by (simp add: power_divide power_mult_distrib)
  have "(100/81::real)*h^2 < 4*h^2"
    by (rule mult_strict_right_mono[OF _ hp]) simp
  then show ?thesis using a b d w bound by linarith
qed

text \<open>The adjugate gives integral coefficients for the transformed basis
when the determinant is a unit. The identity is an exact integer ring law.\<close>

lemma unimodular_integer_span:
  fixes a b c d e f g h i A B D :: int
  defines "det \<equiv> a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)"
  assumes unit: "det = 1 \<or> det = -1"
  obtains x y z :: int where
    "x*a+y*d+z*g = A" "x*b+y*e+z*h = B" "x*c+y*f+z*i = D"
proof -
  let ?x = "det*(A*(e*i-f*h)+B*(f*g-d*i)+D*(d*h-e*g))"
  let ?y = "det*(A*(c*h-b*i)+B*(a*i-c*g)+D*(b*g-a*h))"
  let ?z = "det*(A*(b*f-c*e)+B*(c*d-a*f)+D*(a*e-b*d))"
  have square: "det*det = 1" using unit by auto
  have id1: "?x*a+?y*d+?z*g = (det*det)*A"
    unfolding det_def by (simp add: algebra_simps)
  have id2: "?x*b+?y*e+?z*h = (det*det)*B"
    unfolding det_def by (simp add: algebra_simps)
  have id3: "?x*c+?y*f+?z*i = (det*det)*D"
    unfolding det_def by (simp add: algebra_simps)
  show thesis by (rule that[of ?x ?y ?z]) (use id1 id2 id3 square in simp_all)
qed

lemma finite_height_norm_contradiction:
  fixes h a b d w q :: real
  assumes positive: "0 < h"
    and bounds: "\<bar>a\<bar> \<le> h" "\<bar>b\<bar> \<le> h" "\<bar>d\<bar> \<le> h" "\<bar>w\<bar> \<le> 10*h/9"
    and exact: "q = a^2+b^2+d^2+w^2"
    and lower: "7*h^2 \<le> q"
  shows False
  using bounded_relation_vector_norm[OF positive bounds] exact lower by linarith

text \<open>The checker supplies the transformed rows and their Gram entries.
The final decimal-error bound is kept as an explicit hypothesis.\<close>

theorem finite_checker_height_sound:
  fixes u00 u01 u02 u10 u11 u12 u20 u21 u22 A B D :: int
    and F S K H w0 w1 w2 g00 g11 g22 g01 g02 g12 delta2 delta3 :: real
  defines "det \<equiv> u00*(u11*u22-u12*u21)-u01*(u10*u22-u12*u20)+u02*(u10*u21-u11*u20)"
  defines "w0 \<equiv> of_int u00*F+of_int u01*S+of_int u02*K"
  defines "w1 \<equiv> of_int u10*F+of_int u11*S+of_int u12*K"
  defines "w2 \<equiv> of_int u20*F+of_int u21*S+of_int u22*K"
  defines "g00 \<equiv> (of_int u00)^2+(of_int u01)^2+(of_int u02)^2+w0^2"
  defines "g11 \<equiv> (of_int u10)^2+(of_int u11)^2+(of_int u12)^2+w1^2"
  defines "g22 \<equiv> (of_int u20)^2+(of_int u21)^2+(of_int u22)^2+w2^2"
  defines "g01 \<equiv> of_int u00*of_int u10+of_int u01*of_int u11+of_int u02*of_int u12+w0*w1"
  defines "g02 \<equiv> of_int u00*of_int u20+of_int u01*of_int u21+of_int u02*of_int u22+w0*w2"
  defines "g12 \<equiv> of_int u10*of_int u20+of_int u11*of_int u21+of_int u12*of_int u22+w1*w2"
  defines "delta2 \<equiv> g00*g11-g01*g01"
  defines "delta3 \<equiv> g00*g11*g22+2*g01*g02*g12-g00*g12*g12-g11*g02*g02-g22*g01*g01"
  assumes unit: "det = 1 \<or> det = -1"
    and positive: "0 < H" "0 < g00" "0 < delta2"
    and minors: "7*H^2 \<le> g00" "7*H^2*g00 \<le> delta2" "7*H^2*delta2 \<le> delta3"
    and bounded: "\<bar>of_int A\<bar> \<le> H" "\<bar>of_int B\<bar> \<le> H" "\<bar>of_int D\<bar> \<le> H"
    and error: "\<bar>of_int A*F+of_int B*S+of_int D*K\<bar> \<le> 10*H/9"
  shows "A = 0 \<and> B = 0 \<and> D = 0"
proof (rule ccontr)
  assume nonzero: "\<not> (A = 0 \<and> B = 0 \<and> D = 0)"
  obtain x y z :: int where coordinates:
    "x*u00+y*u10+z*u20 = A" "x*u01+y*u11+z*u21 = B" "x*u02+y*u12+z*u22 = D"
    using unimodular_integer_span[where a=u00 and b=u01 and c=u02 and d=u10 and e=u11 and f=u12 and g=u20 and h=u21 and i=u22 and A=A and B=B and D=D] unit
    unfolding det_def by blast
  have nz: "x \<noteq> 0 \<or> y \<noteq> 0 \<or> z \<noteq> 0" using coordinates nonzero by auto
  let ?q = "g00*(of_int x)^2+g11*(of_int y)^2+g22*(of_int z)^2+
    2*g01*(of_int x)*(of_int y)+2*g02*(of_int x)*(of_int z)+2*g12*(of_int y)*(of_int z)"
  have lower: "7*H^2 \<le> ?q"
    using gram_three_nonzero_integer_bound[where a=g00 and b=g11 and c=g01 and d=g02 and e=g12 and f=g22 and threshold="7*H^2" and x=x and y=y and z=z]
      positive minors nz unfolding delta2_def delta3_def by simp
  have cast_coordinates:
    "of_int x*of_int u00+of_int y*of_int u10+of_int z*of_int u20 = (of_int A :: real)"
    "of_int x*of_int u01+of_int y*of_int u11+of_int z*of_int u21 = (of_int B :: real)"
    "of_int x*of_int u02+of_int y*of_int u12+of_int z*of_int u22 = (of_int D :: real)"
    by (simp_all only: coordinates[symmetric] of_int_add of_int_mult)
  have exact: "?q = (of_int A)^2+(of_int B)^2+(of_int D)^2+(of_int A*F+of_int B*S+of_int D*K)^2"
    unfolding cast_coordinates[symmetric] g00_def g11_def g22_def g01_def g02_def g12_def w0_def w1_def w2_def
    by (simp add: power2_eq_square algebra_simps)
  show False by (rule finite_height_norm_contradiction[OF positive(1) bounded error exact lower])
qed


lemma height_relation_error:
  fixes A B D :: int and H :: real
  assumes pos: "0 < H"
    and b: "\<bar>of_int B\<bar> \<le> H" and d: "\<bar>of_int D\<bar> \<le> H"
    and relation: "of_int A + of_int B * sqrt 2 + of_int D * height_mask i = 0"
  shows "\<bar>of_int A * 10^1000 + of_int B * of_int (floor (10^1000 * sqrt 2)) +
      of_int D * real (height_prefix i 999)\<bar> \<le> 10*H/9"
proof -
  let ?F = "(10::real)^1000"
  let ?s = "of_int (floor (?F * sqrt 2)) :: real"
  let ?k = "real (height_prefix i 999)"
  have root: "\<bar>?s - ?F * sqrt 2\<bar> \<le> 1"
    using floor_correct[of "?F * sqrt 2"] by linarith
  have mask: "\<bar>?k - ?F * height_mask i\<bar> \<le> 1/9"
    using height_mask_999[of i] by linarith
  have h1: "\<bar>of_int B * (?s - ?F * sqrt 2)\<bar> \<le> H"
    using mult_mono[OF b root less_imp_le[OF pos] abs_ge_zero] by (simp only: abs_mult mult_1_right)
  have h2: "\<bar>of_int D * (?k - ?F * height_mask i)\<bar> \<le> H*(1/9)"
    using mult_mono[OF d mask less_imp_le[OF pos] abs_ge_zero] by (simp only: abs_mult mult_1_right)
  have identity: "of_int A * ?F + of_int B * ?s + of_int D * ?k =
      of_int B * (?s - ?F * sqrt 2) + of_int D * (?k - ?F * height_mask i)"
    using arg_cong[where f="\<lambda>x. x * ?F", OF relation]
    by (simp only: algebra_simps mult_zero_left; linarith)
  show ?thesis unfolding identity using h1 h2 by linarith
qed

ML \<open>
  val checked = @{thms height_relation_error
    height_last_nonzero_projection gram_three_fraction_free gram_three_last_coordinate gram_three_nonzero_integer_bound bounded_relation_vector_norm
    unimodular_integer_span finite_height_norm_contradiction finite_checker_height_sound};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted height projection proof";
\<close>
end
