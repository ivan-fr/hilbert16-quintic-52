# Independent exact rational verification over Q (zero sqrt(d)) on a 6x6 grid,
# exact Euler angular and degree-4 divergence identities, plus rational budgets.
include("decimal.jl")

function verify_rational_field()
    p, k, g, d, u, v, b, L, N, X, Y, T, C = decimal.(readlines("data/params.txt"))
    rem = decimal.(readlines("data/remote_h5.txt"))
    @assert length(rem) == 23
    witness = Dict(first(r) => last(r) for r in split.(readlines("data/witness_h5.tsv")) if !isempty(r))
    δ = decimal(witness["delta"])
    η = decimal(witness["eta"])
    ε = decimal(witness["epsilon"])
    rad = decimal(witness["d"])
    @assert (δ, η, ε, rad) == (decimal("1e-240"), 0, decimal("1e-120"), d)

    r_str = strip(read("data/sqrt_d_rat.txt", String))
    @assert witness["r_d"] == r_str
    r_d = decimal(r_str)
    @assert 1 // 5 < r_d < 1 // 4
    @assert 4 // 100 < d < 1
    @assert 0 < d - r_d^2 < decimal("1e-220")

    raw_rows = [split(s) for s in readlines("data/field_rational_h5.tsv") if !isempty(strip(s)) && !startswith(strip(s), "#")]
    poly = Dict{Tuple{Int, Int, Int}, Rational{BigInt}}()
    for (cs, is_, js, ns, ds) in raw_rows
        comp, i, j = parse(Int, cs), parse(Int, is_), parse(Int, js)
        @assert comp in (0, 1) && i >= 0 && j >= 0 && 1 <= i + j <= 5
        key = (comp, i, j)
        @assert !haskey(poly, key)
        val = parse(BigInt, ns) // parse(BigInt, ds)
        @assert !iszero(val)
        poly[key] = val
    end
    @assert length(raw_rows) == length(poly) == 40
    @assert count(((c, _, _),) -> c == 0, keys(poly)) == 20
    @assert count(((c, _, _),) -> c == 1, keys(poly)) == 20
    @assert count(((_, i, j),) -> i + j == 5, keys(poly)) == 12

    function calc(x, y)
        z1 = r_d * x
        z2 = y - p * x
        t1 = z1^2
        t2 = z2^2
        ell = t1 + t2
        c2 = t1 - t2
        s2 = 2 * z1 * z2
        c3 = z1 * (t1 - 3 * t2)
        s3 = z2 * (3 * t1 - t2)
        c4 = t1^2 - 6 * t1 * t2 + t2^2
        s4 = 4 * z1 * z2 * c2
        c5 = z1 * (t1^2 - 10 * t1 * t2 + 5 * t2^2)
        s5 = z2 * (5 * t1^2 - 10 * t1 * t2 + t2^2)
        c6 = t1^3 - 15 * t1^2 * t2 + 15 * t1 * t2^2 - t2^3
        s6 = 6 * t1^2 * z1 * z2 - 20 * t1 * t2 * z1 * z2 + 6 * t2^2 * z1 * z2

        P5 = (rem[1] * z1 + rem[2] * z2) * ell^2 + (rem[3] * c3 + rem[4] * s3) * ell + rem[5] * c5 + rem[6] * s5
        P6 = rem[7] * ell^3 + (rem[8] * c2 + rem[9] * s2) * ell^2 + (rem[10] * c4 + rem[11] * s4) * ell + rem[12] * c6 + rem[13] * s6
        B3 = (rem[14] * z1 + rem[15] * z2) * ell + rem[16] * c3 + rem[17] * s3
        B4 = rem[18] * ell^2 + (rem[19] * c2 + rem[20] * s2) * ell + rem[21] * c4 + rem[22] * s4

        H = x^2 - b * y^2 + u * x^3 + v * x^2 * y + y^3 - (z2 * (y - k * x) - d * x^2)^2 - (g * x * z2)^2
        D2 = X * x^2 + Y * x * y + T * y^2
        linear = L * x + N * y
        K = H + δ * P5 + δ^2 * P6
        R_pot = ε * ((C + η) / 2 + linear / 3 + D2 / 4 + δ * B3 / 4 + δ^2 * B4 / 5)
        divergence = ε * (C + η + linear + D2 + 5 * δ * B3 / 4 + 6 * δ^2 * B4 / 5)
        # Homogeneous Euler sum sum_{m=1}^5 (m+1) K^{(m+1)}
        euler = 2 * (x^2 - b * y^2) + 3 * (u * x^3 + v * x^2 * y + y^3) -
                4 * ((z2 * (y - k * x) - d * x^2)^2 + (g * x * z2)^2) +
                5 * δ * P5 + 6 * δ^2 * P6
        return K, R_pot, divergence, euler
    end

    # Exact 7-point degree-6 forward finite-difference stencil for partial derivatives of sextic K.
    stencil = [-147, 360, -450, 400, -225, 72, -10]
    for m in 0:6
        @assert sum(stencil[i + 1] * i^m for i in 0:6) == (m == 1 ? 60 : 0)
    end
    for x in 0:5, y in 0:5
        grad(a, c) = sum(stencil[i + 1] * first(calc(x + a * i, y + c * i)) for i in 0:6) // 60
        _, rpot, divergence, euler = calc(x, y)
        val_f = sum(val * x^i * y^j for ((c, i, j), val) in poly if c == 0)
        val_g = sum(val * x^i * y^j for ((c, i, j), val) in poly if c == 1)
        @assert val_f == x * rpot - grad(0, 1)
        @assert val_g == y * rpot + grad(1, 0)
        @assert x * val_g - y * val_f == euler
        div = sum(
            val * (c == 0 ? i * x^max(0, i - 1) * y^j : j * x^i * y^max(0, j - 1))
            for ((c, i, j), val) in poly
        )
        @assert div == divergence
    end

    # Remote rational-approximation perturbation budgets (|tau| < 13 * 10^-220).
    ten(n) = (big(10) // 1)^n
    tau = 13 * ten(-220)
    @assert (ten(5) * δ + ten(4) * δ^2) / ε + ten(4) * δ + (4000 / ε + 20) * tau < ten(-80)
    @assert ten(4) * δ + 20 * tau < ten(-210)
    @assert ten(3) * δ + 100 * tau < ten(-200)
    println("Exact rational quintic witness (40 terms over Q, 12 deg-5), Euler & divergence on 6x6 grid, and rational budgets verified.")
end

abspath(PROGRAM_FILE) == (@__FILE__) && verify_rational_field()
