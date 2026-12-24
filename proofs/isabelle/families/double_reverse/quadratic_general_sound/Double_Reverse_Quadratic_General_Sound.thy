theory Double_Reverse_Quadratic_General_Sound
  imports Double_Reverse_Quadratic_Sound.Double_Reverse_Quadratic_Sound
begin

theorem quadratic_checker_height_general:
  fixes u00 u01 u02 u10 u11 u12 u20 u21 u22 A B D :: int
    and F S K H c e w0 w1 w2 g00 g11 g22 g01 g02 g12 delta2 delta3 :: real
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
    and error_class: "0 \<le> e" "3+e^2 < c"
    and minors: "c*H^2 \<le> g00" "c*H^2*g00 \<le> delta2" "c*H^2*delta2 \<le> delta3"
    and bounded: "\<bar>of_int A\<bar> \<le> H" "\<bar>of_int B\<bar> \<le> H" "\<bar>of_int D\<bar> \<le> H"
    and error: "\<bar>of_int A*F+of_int B*S+of_int D*K\<bar> \<le> e*H"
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
  have c_positive: "0 < c" using error_class zero_le_power2[of e] by linarith
  have lower: "c*H^2 \<le> ?q"
    using gram_three_nonzero_integer_bound[where a=g00 and b=g11 and c=g01 and d=g02 and e=g12 and f=g22 and threshold="c*H^2" and x=x and y=y and z=z]
      positive minors nz c_positive unfolding delta2_def delta3_def by simp
  have cast_coordinates:
    "of_int x*of_int u00+of_int y*of_int u10+of_int z*of_int u20 = (of_int A :: real)"
    "of_int x*of_int u01+of_int y*of_int u11+of_int z*of_int u21 = (of_int B :: real)"
    "of_int x*of_int u02+of_int y*of_int u12+of_int z*of_int u22 = (of_int D :: real)"
    by (simp_all only: coordinates[symmetric] of_int_add of_int_mult)
  have exact: "?q = (of_int A)^2+(of_int B)^2+(of_int D)^2+(of_int A*F+of_int B*S+of_int D*K)^2"
    unfolding cast_coordinates[symmetric] g00_def g11_def g22_def g01_def g02_def g12_def w0_def w1_def w2_def
    by (simp add: power2_eq_square algebra_simps)
  have upper: "(of_int A)^2+(of_int B)^2+(of_int D)^2+
      (of_int A*F+of_int B*S+of_int D*K)^2 < c*H^2"
    by (rule quadratic_vector_norm[OF positive(1) error_class bounded error])
  show False using upper exact lower by linarith
qed


ML \<open>
  val checked = @{thms quadratic_checker_height_general};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted general quadratic norm bridge";
\<close>
end
