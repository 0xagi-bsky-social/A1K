// Independent caller for checking forced-edge score maxima on arbitrary integer tables.
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
using Grade=std::array<int,10>;
#include "assignment_bounds.hpp"
int main(){int k;while(std::cin>>k){std::vector<int> c(k);Grade h{};for(int& x:c)std::cin>>x;for(int& x:h)std::cin>>x;int m[19][10];for(int t=0;t<k;t++)for(int& x:m[t])std::cin>>x;AssignmentBounds b(c,h,m);std::cout<<b.optimum;for(int i=0;i<k;i++)for(int j=0;j<10;j++)if(h[j])std::cout<<' '<<b.rest[i][j];std::cout<<'\n';}}
