// Count actual extensions consistent with a fixed spanning private-point subfamily.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using Mask = std::uint32_t;
using Family = std::vector<Mask>;

bool sunflower(Mask a, Mask b, Mask c) {
    return (a & b) == (a & c) && (a & b) == (b & c);
}

bool admissible(Mask row, const Family &base) {
    for (size_t i = 0; i < base.size(); ++i) {
        if (row == base[i] || !(row & base[i])) return false;
        for (size_t j = 0; j < i; ++j)
            if (sunflower(row, base[i], base[j])) return false;
    }
    return true;
}

Family candidates(const Family &base, int size) {
    Family pool;
    for (int a = 0; a < size; ++a)
        for (int b = 0; b < a; ++b)
            for (int c = 0; c < b; ++c)
                for (int d = 0; d < c; ++d) {
                    Mask row = (1u<<a)|(1u<<b)|(1u<<c)|(1u<<d);
                    if (admissible(row, base)) pool.push_back(row);
                }
    return pool;
}

bool has_extension(const Family &pool, Family &chosen, int need) {
    if (need <= 0) return true;
    if (static_cast<int>(pool.size()) < need) return false;
    std::vector<Family> colors;
    for (Mask v : pool) {
        auto free = std::find_if(colors.begin(), colors.end(), [&](const Family &color) {
            return std::none_of(color.begin(), color.end(), [&](Mask w) {
                if (!(v&w)) return false;
                return std::none_of(chosen.begin(), chosen.end(),
                                    [&](Mask c) { return sunflower(v,w,c); });
            });
        });
        if (free == colors.end()) colors.push_back({v});
        else free->push_back(v);
    }
    if (static_cast<int>(colors.size()) < need) return false;
    Family ordered;
    for (const Family &color : colors) ordered.insert(ordered.end(), color.begin(), color.end());
    for (int k = static_cast<int>(colors.size()); k >= need; --k) {
        for (size_t i = 0; i < colors[k-1].size(); ++i) {
            Mask v = ordered.back(); ordered.pop_back();
            Family next;
            for (Mask w : ordered) {
                if ((v&w) && std::none_of(chosen.begin(), chosen.end(),
                                          [&](Mask c) { return sunflower(v,w,c); }))
                    next.push_back(w);
            }
            chosen.push_back(v);
            if (has_extension(next, chosen, need-1)) return true;
            chosen.pop_back();
        }
    }
    return false;
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 4) return 2;
    int minimum_support = std::stoi(argv[1]);
    int target = std::stoi(argv[2]);
    int maximum_support = argc == 4 ? std::stoi(argv[3]) : 26;
    if (minimum_support < 4 || minimum_support > 26 || target < 1) return 2;
    std::map<int,std::array<std::size_t,3>> stats;
    int m;
    while (std::cin >> m) {
        Family link(m);
        Mask used = 0;
        for (Mask &triple : link) {
            if (!(std::cin >> triple)) return 2;
            used |= triple;
        }
        int core = __builtin_popcount(used);
        if (used != (1u<<core)-1) return 2;
        for (int doubles = 0; doubles < (1<<m); ++doubles) {
            int size = core + m + __builtin_popcount(static_cast<unsigned>(doubles));
            if (size < minimum_support || size > maximum_support) continue;
            Family base;
            int leaf = core;
            for (int i = 0; i < m; ++i) {
                base.push_back(link[i] | (1u<<leaf++));
                if (doubles & (1<<i)) base.push_back(link[i] | (1u<<leaf++));
            }
            Family pool = candidates(base, size);
            std::size_t bound = base.size() + pool.size();
            auto &row = stats[size];
            ++row[0];
            row[1] = std::max(row[1], bound);
            if (bound >= static_cast<std::size_t>(target)
                && has_extension(pool, base, target - static_cast<int>(base.size()))) {
                if (row[2] == 0) {
                    std::cerr << size << ' ' << base.size();
                    for (Mask value : base) std::cerr << ' ' << value;
                    std::cerr << '\n';
                }
                ++row[2];
            }
        }
    }
    for (auto [size,r] : stats)
        std::cout << size << " boards " << r[0] << " max_base_plus_candidates "
                  << r[1] << " exact_extensions_at_" << target << " " << r[2] << "\n";
}
