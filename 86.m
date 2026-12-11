/*
Showing that X_0(86) has no translates of E in W_8^1 over F_5?
(genus 10, mult 2)
*/
// SetSeed(3141,0) for equations; 

// Pick a prime of good reduction
p := 5;

print "Initializing curves.";

P9F<a,b,c,d,e,f,g,h,i,j> := ProjectiveSpace(GF(p),9);
P2F<x,y,z> := ProjectiveSpace(GF(p),2);

// equations from geteqns.m
XF := Curve(P9F, [
    -a*d + a*i + e*i - g*i,
    a^2 + a*c - a*i - b*i + f*i + g*i,
    a*f - a*g - g*i + i^2 - b*j + f*j + i*j,
    a*e + a*g + f*g + a*h - e*i - h*i,
    -a^2 - a*b + a*f - f*g + e*i + h*i - a*j - b*j + f*j + g*j,
    a^2 - a*g - f*g - a*h - f*i + a*j + e*j + i*j,
    a^2 - a*d + a*g - a*j + b*j - e*j - f*j,
    -a^2 + a*d - f*g + d*j + f*j + g*j,
    a^2 + a*c - e*i - h*i + a*j + c*j,
    -a*b + a*c - a*i + d*i - i^2 - b*j + e*j,
    -a*g + f*g - b*i + c*i + f*i - g*i - b*j - g*j,
    b^2 + c*d - a*e - b*e - c*e + a*g - b*g - b*h + f*h - h*i - i^2 - a*j - f*j 
        + g*j - h*j,
    -a*b + a*c - b*c - c*d + a*e + c*e - b*f + c*f - a*g - a*i + g*i + h*i - c*j
        + f*j,
    -b*c + c^2 - c*d + a*e + b*e + a*f - a*g - b*g + f*g + h*i + i^2 - e*j - 
        g*j,
    a^2 + b*e + f^2 + a*g + g^2 + b*h + g*i + c*j + e*j - f*j + h*j,
    b*g + d*g - g^2 - e*i - g*i - h*i - e*j - h*j,
    c*g - e*g + g*i + a*j - d*j + e*j,
    -a*e + c*g - g^2 - a*h - g*i + b*j - c*j - e*j - f*j - g*j - h*j,
    -a^2 + b*c + a*f - c*f + e*f - b*g + d*i + e*i + h*i,
    -a^2 - b*c - a*e - b*e + c*e - a*f + c*f + a*g + g^2 - b*h + e*h + f*h - h*i
        - i^2 + e*j + g*j,
    -a*b + a*c - b*c + c^2 - b*e + e^2 - b*h + e*h - a*i - c*i,
    -a^2 + b*c - b*d + c*d - b*e - c*e + e^2 + a*g + f*g + a*h + b*i - a*j - 
        c*j,
    -b*d + a*e + c*e + d*f - b*g + f*g + b*i - e*i - f*i + b*j - c*j - f*j - 
        g*j,
    -a^2 - c*d + b*e - a*f + a*g + d*g + e*g + b*h + c*i + d*i + e*i + h*i - 
        i^2,
    a*d - a*e + d*e - b*f + f^2 - a*g + b*g - e*g - d*i - e*i + i^2,
    b*c + a*d + a*g + e*g - f*g + b*h + c*h - e*h - f*h + b*i - f*i + g*i + h*i 
        + b*j + h*j,
    -b*c + c^2 + c*f - b*g + g^2 - a*h + d*h + g*i + a*j + b*j + c*j + h*j,
    -a*b + b^2 + a*c + b*d + d^2 - a*e - b*e - b*f + f^2 - f*g - d*i + g*i + e*j
        + g*j
]);

EF := Curve(P2F, -x^3 - x^2*z + y^2*z + y*z^2);

phiF := map<XF -> EF | [
    2*e*i + 2*h*i + e*j + h*j,
    -d*g + g^2 + 2*a*h - b*h + c*h - d*h + e*h + f*h + 2*g*h + h^2 - d*i + 3*f*i
        + 4*g*i + h*i - 2*a*j + c*j - d*j - 2*e*j - h*j - 4*i*j,
    -e*i - 2*f*i - h*i + a*j - b*j + c*j + e*j
]>;

//
assert Genus(XF) eq 10;
assert IsReduced(XF);
assert IsIrreducible(XF);

// print "testing memory capabilities";
// deg_8 := Places(XF,8);

// print "success!!!!!";


E := EllipticCurve([ 0, 1, 1, 0, 0 ]);
E := ChangeRing(E, GF(p));

// assert #Points(E) eq 10;
assert Order(E![0,0,1]) eq #Points(E);
assert IsIsomorphic(E,EF);

bool, iso := IsIsomorphic(E,EF);

P := EF![0,0,1];
assert iso(E![0,0,1]) eq P;

print "Computing pullbacks.";

zero := EF![0,1,0];

Da := Pullback(phiF,Place(P));
Db := Pullback(phiF, Place(zero));
D0 := Da -Db;

print "Finding all deg 8 divisors which are sums.";

// Get all places of degree <= 7
place_list := [];
for d in [1..7] do
    deg_d := Places(XF,d);
    Append(~place_list, deg_d);
    print "- Added places of degree", d;
end for;

divs := [];

// only consider ones that can possibly move: 
// XF(F5) has order 6, so there is always a fiber with between 1 and 6 rational points
// iterate based on number of rational points in fiber
number_of_points := #place_list[1];

// i is number of rational points in fiber
for i in {2..6} do
	// need the possibilities for the rest of the fiber
	parts := Partitions(8 - i);
	good_parts := [];
	for P in parts do
	    // no rational points in the rest of the fiber
	    if Multiplicity(P, 1) le 0 then
		Append(~good_parts, P);
	    end if;
	end for;
	for part in good_parts do
		deg_part := CartesianProduct([place_list[d] : d in part]);
		part;
		total := #deg_part*#Subsets({1..number_of_points}, i);
		printf "number of divisors to check %o\r", #divs;
		counter:=1;
		// each element of deg_part is a tuple of places whose degrees sum to 8-i
		for summands in deg_part do
			// construct D as the sum of the lower degree places
			// start with higher degree places
			len := #summands;
			D1 := 0*Divisor(summands[1]);
			for j in [1..len] do
				D1 := D1 + Divisor(summands[j]);
			end for;
			for sub in Subsets({1..number_of_points}, i) do
				
				// progress check
				if counter mod 100 eq 0 then
				    printf "%o of %o divisors of type %o analyzed\r", counter, total, part;
				end if;
				
				// add rational points to D
				D := D1;
				for index in sub do
					D := D + Divisor(place_list[1][index]);
				end for;

				// check the dimension of L(D)
				dim := Dimension(D);

				// if D moves, add to list
				if dim gt 1 then
				    Append(~divs, D);
				end if;

				counter:= counter +1;
			end for;
		end for;
	end for;
end for;

// For each degree 8 divisor that moves, check if its translate by D0 also moves
todo := [];
for D in divs do
    dim := Dimension(RiemannRochSpace(D+D0));
    if dim gt 1 then
        Append(~todo, D);
    end if;
end for;

print "\nNr. of divisors D such that D+D0 in W_8^1:", #todo;

// For the deg 8 divisors D such that D and D+D0 move, check all translates D+i*D_0
todo2 := [];
for D in todo do
    dims := [Dimension(RiemannRochSpace(D+i*D0)) : i in [1..#Points(EF)]];
    if Minimum(dims) gt 1 then
        Append(~todo2, D);
    end if;
end for;

print "Nr. of divisors D such that D+iD0 in W_8^1 for all i:", #todo2;

assert #todo2 eq 0;
