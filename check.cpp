// Integer interval certificate for 3 <= p <= 9. Build with C++20.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <source_location>
#include <vector>

using Z = std::int64_t;
using W = __int128_t;
constexpr Z Q = Z(1) << 32;

void check(bool test, std::source_location at = std::source_location::current()) {
    if (!test) {
        std::cerr << "certificate failed at line " << at.line() << '\n';
        std::exit(1);
    }
}

// [lo/Q, hi/Q]. All endpoints are kept strictly inside (-2^62, 2^62).
struct I {
    Z lo, hi;
    I(int n = 0) : lo(Z(n)*Q), hi(lo) { check(-1000000 < n && n < 1000000); }
    static I raw(W l, W r) {
        check(-(W(1)<<62) < l && l <= r && r < (W(1)<<62));
        I x;
        x.lo = Z(l); x.hi = Z(r);
        return x;
    }
};

I operator+(I x, I y) { return I::raw(x.lo+y.lo, x.hi+y.hi); }
I operator-(I x, I y) { return I::raw(x.lo-y.hi, x.hi-y.lo); }
I operator*(I x, I y) {
    auto [l,r] = std::minmax({W(x.lo)*y.lo, W(x.lo)*y.hi, W(x.hi)*y.lo, W(x.hi)*y.hi});
    return I::raw(l >> 32, -((-r) >> 32));
}
I sq(I x) {
    I s = x*x;
    return I::raw(std::max(Z(0),s.lo),s.hi);
}
I inv(I x) {
    check(x.lo > 0);
    return I::raw(W(Q)*Q/x.hi, (W(Q)*Q+x.lo-1)/x.lo);
}
I operator/(I x, I y) { return x*inv(y); }
I box(int i, int j, int n) { return I::raw(i*Q,j*Q)/n; }
const I pi = I::raw(13493037704,13493037705);

// 1-cos x = s*(1 - s*T(x)/6), s=x^2/2. Alternating series.
I T(I x) {
    check(x.lo >= -4*Q && x.hi <= 4*Q);
    I y = sq(x), t = I::raw(0,Q);
    for (int j = 22; j >= 6; j -= 2) t = 1-y/((j-1)*j)*t;
    return t;
}

// 1-cos(pi*t); reducing about a multiple of pi also works across extrema.
I C(I t) {
    int j = int((t.lo+Q/2) >> 32);
    I x = pi*(t-j), s = sq(x)/2;
    I u = s*(1-s*T(x)/6);
    if (j%2) u = 2-u;
    return I::raw(std::max(Z(0),u.lo),std::min(2*Q,u.hi));
}

// On the diagonal chart (j=0, t near 0), u,v,w store U_h,U_1,U_l;
// diff,scaled store E_1-E_h,E_l-E_h. Off it, diff is just u-v.
struct Cell {
    I u, v, w, diff, scaled, s;
    bool diagonal;
};

std::vector<Cell> grid(int p, int n, I h, I l, I end, int N) {
    std::vector<Cell> cells;
    cells.reserve(p*N);
    for (int i = 0; i < N; ++i) {
        I t = end*box(i,i+1,N), z = pi*t, s = sq(z)/2;
        I E = sq(h)*T(h*z)/6, U = 1-s*E;
        for (int j = 0; j < p; ++j) {
            if (j == 0 && t.hi <= Q/2) {
                I F = T(z)/6, G = sq(l)*T(l*z)/6;
                cells.push_back({U,1-s*F,1-s*G,F-E,G-E,s,true});
            } else {
                I u = s*U, v = C(t+I(2*j)/p), w = C(l*t+I(2*n*j)/p);
                cells.push_back({u,v,w,u-v,0,0,false});
            }
        }
    }
    return cells;
}

I S(const std::vector<Cell>& cells, I b) {
    I sum;
    for (auto& c : cells) {
        I d = (1-b)*c.u+b*c.v;
        sum = sum+c.diff*sq(inv(d));
    }
    return sum;
}

I H(const std::vector<Cell>& cells, I h, I l, I b) {
    I a = 1-b, m = a+b*sq(h), M = m*a*b, L = sq(l), sum;
    for (auto& c : cells) {
        I r = inv(a*c.u+b*c.v);
        if (c.diagonal) {
            I w = L*c.s*c.w;
            sum = sum + (4-w)*M*c.s*sq(c.diff*r)*r
                + L*(c.scaled-b*c.diff+m*c.w*c.u*c.v*r)*sq(r);
        } else {
            sum = sum + ((4-c.w)*M*sq(c.diff*r)+L)*r
                + c.w*(m*c.u*c.v*r-1)*sq(r);
        }
    }
    return sum;
}

// The exceptional mixed variation. P[i]=(1-cos(i*t))/y, D[i]=(P[i]-i^2)/y.
I mixed(I b) {
    I B = 9*b/(16-7*b), A = 1-B, L = 9+7*B, sum;
    I weights[7] = {0,9*B/32,729*A/512,0,0,25*B/32,25*A/512};
    const int N = 32768;
    for (int i = 0; i < N; ++i) {
        I y = C(box(i,i+1,N)), x = 1-y;
        I P[7] = {0,1,2*(2-y),sq(1+2*x)}, D[7];
        P[4] = 4*sq(x)*P[2];
        P[5] = sq(4*sq(x)+2*x-1);
        P[6] = P[2]*sq(4*sq(x)-1);
        for (int j = 2; j <= 6; ++j)
            D[j] = y.lo > Q/4 ? (P[j]-j*j)/y : 2*D[j-1]-D[j-2]-2*P[j-1];
        I r = inv(A*P[3]+B*P[4]), f = A*D[3]+B*D[4];
        I R = y*(10*sq(y)-30*y+21)/4, num;
        for (int j : {1,2,5,6}) num = num+weights[j]*(j*j*f-L*D[j]);
        sum = sum+(num+4*L*A*B*y*sq(R)*r)*sq(r);
    }
    return sum/N;
}

constexpr int cutoff = 8;

struct Margins {
    int count = 0;
    Z left = std::numeric_limits<Z>::max(), right = left, variation = left;
};

void run(Margins& out, int p, int k, I h, I end, bool tail, bool special) {
    I l = h*k/p;
    int lo = special ? 440 : 360, hi = special ? 450 : (p == 3 ? 460 : 550);
    int step = special ? 1 : (p == 3 ? 2 : 10);
    check(lo < hi && (hi-lo)%step == 0);
    int N = int((end.hi*(p == 3 ? 1024 : 256))/Q)+1;
    auto cells = grid(p,p/2,h,l,end,N);
    I dz = pi*end/N;
    // h*cot(h*R/2) <= (2/R)*(1-(h*R)^2/12) on the omitted tail.
    I R = cutoff*pi, rem = tail ? (2*p/R)*(1-sq(h*R)/12) : I(0);
    I left = I(lo)/1000, right = I(hi)/1000;
    I sl = S(cells,left)*dz+rem/sq(1-left), sr = S(cells,right)*dz;
    check(sl.hi < 0 && sr.lo > 0);
    out.left = std::min(out.left,-sl.hi);
    out.right = std::min(out.right,sr.lo);
    for (int j = lo; j < hi; j += step) {
        I b = box(j,j+step,1000), a = 1-b, m = a+b*sq(h);
        I err = rem*(m*(4*b+2/(a*(cutoff*cutoff)))/sq(a)+sq(l)/a);
        I val = special ? mixed(b) : H(cells,h,l,b)*dz+err;
        check(val.hi < 0);
        out.variation = std::min(out.variation,-val.hi);
    }
    ++out.count;
}

int main() {
    std::cout << "p  boxes  lower bounds in thousandths: -S(left), S(right), -variation\n";
    for (int p = 3; p <= 9; ++p) {
        Margins out;
        for (int i = 1; i < p; ++i) {
            if (std::gcd(p,i) != 1) continue;
            int k = ((p/2)*i)%p;
            if (p == 3 || 2*k > p) k -= p;
            for (int q = p+i; q < cutoff*p; q += p)
                run(out,p,k,I(p)/q,I(q)/p,false,p == 3 && q == 4);
            int pieces = p == 3 ? 16 : 4;
            for (int j = 0; j < pieces; ++j)
                run(out,p,k,box(j,j+1,pieces*cutoff),cutoff,true,false);
        }
        std::cout << p << "  " << out.count;
        for (Z margin : {out.left,out.right,out.variation})
            std::cout << "  " << Z(1000*W(margin)/Q);
        std::cout << std::endl;
    }
}
